# Mutation smoke for the walking skeleton (Phase 1, item 6)

Six mutants of the walking-skeleton binary (`kernels/spike_sum/sum.o`) or of its reference model
(`sumModel`). Each one has a concrete counterexample input, and each is **killed by a
kernel-checked Lean theorem in the trusted semantics**: `Specs.Dsl.subroutine_ok`, i.e.
`StepReaches` over `Arm64.Step Program.pureMem`. The script confirms the binary mutants under qemu.

| # | Kind | Mutation | Counterexample `xs` | original → | mutant → | Lean kill (trusted semantics) | Caught by the real-number skeleton post? |
|---|---|---|---|---|---|---|---|
| m1 | binary | `fadd s0,s0,s1` → `fsub s0,s0,s1` (`m1_fsub.s`) | `[1.0, 2.0, 3.0]` | `0x40C00000` (6.0) | `0xC0C00000` (−6.0) | `m1_kill : ¬ SkeletonFor m1Code` | yes (`m1_not_accurate`) |
| m2 | binary | off-by-one: extra `sub x1,x1,#1` before the loop, so n−1 iterations and the last element is dropped (`m2_nminus1.s`) | `[1.0, 2.0, 3.0]` | `0x40C00000` | `0x40400000` (3.0) | `m2_kill : ¬ SkeletonFor m2Code` | yes (`m2_not_accurate`) |
| m3 | binary | operands swapped: `fadd s0,s1,s0` (`m3_swap.s`) | `[qNaN 0x7FC00001, qNaN 0x7FC00002]` | `0x7FC00001` | `0x7FC00002` | `m3_kill : ¬ T1For m3Code` | **no**: equal on all non-NaN inputs (RNE addition is commutative), and NaN inputs are not admissible. Only the bit-exact T1 post sees the NaN payload. |
| m4 | binary | wrong destination register: `fadd s1,s0,s1` (`m4_wrongreg.s`) | `[1.0, 2.0, 3.0]` | `0x40C00000` | `0x00000000` | `m4_kill : ¬ SkeletonFor m4Code` | yes (`m4_not_accurate`) |
| M5 | model | reversed order: `sumModelRev xs = sumModel xs.reverse` | `[1.0, 2^-24, 2^-24]` | `0x3F800000` | `0x3F800001` | `rev_kill : ¬ T1ModelFor sumModelRev` (the real binary returns `0x3F800000`); `rev_wrong : ¬ ∀ xs, sumModelRev xs = sumModel xs` | **no**: `rev_accurate` proves the mutant satisfies the γ bound on every admissible input |
| M6 | model | accumulator starts at −0 (`0x80000000`) instead of +0 | `[-0.0]` | `0x00000000` | `0x80000000` | `negZero_kill : ¬ T1ModelFor sumModelNegZero` (the real binary returns +0); `negZero_wrong` | **no**: ±0 have the same real value (`negZero_accurate_ce`) |

Definitions (`lean/FPLean/Mutation/Trusted.lean`):

- `SkeletonFor code` is `SkeletonSumTrusted` with the code bytes replaced by `code`. The
  unmutated instance is `skeletonFor_sum : SkeletonFor sumCodeBytes`.
- `T1For code` is `SumT1Trusted` (bit-exact `v0`, FPSR) for `code`.
- `T1ModelFor model` says the original binary returns `v0 = zeroExtend 128 (model xs)`. The
  unmutated instance is `t1ModelFor_sumModel`.

## How the kills are proved

For each mutant, `mkState code xs` (`lean/FPLean/Skeleton/ConcreteRun.lean`) is a concrete Linux
state. It holds the code at `0x1000` (`r-x`) and the array at `0x2000` (`rw-`), with
`x0 = 0x2000`, `x1 = n`, the return sentinel `x30 = 0x4001` and `sp = 0x10000`. This state
satisfies every hypothesis of `subroutine_ok`. Those hypotheses are proved generically:
`mkState_aapcs`, `mkState_wf`, `mkMem_code` and `mkState_pre`.

The deterministic run is evaluated in the kernel with `decide +kernel` on the trusted
`execInstPure` (`m1_trace` … `m4_trace`, `rev_trace`, `negZero_trace`). It takes K steps
(K = 15, 12, 11, 15, 15, 7). The run never reaches `pc = 0x4001` early, never fetches `SVC #0`,
ends at the sentinel and has the value shown.

`post_of_subroutine_ok` turns `subroutine_ok` into the post at the final state, which gives a
contradiction. The same harness runs the original binary (`orig_trace`, `wxs_trace`) to the
values `sumModel` predicts.

There is a second line of evidence at the ProofLib level (`lean/FPLean/Mutation/Run.lean`).
`m{1..4}_run` symbolically executes the mutated atoms (`include_bytes%` of the committed `.o`
files) on the counterexample and proves an `AbiCallOk` "returns r_mut" contract.

Axioms of all of the above: `[propext, Classical.choice, Quot.sound]` (pinned by
`lean/FPLean/Mutation/AxiomCheck.lean`).

## qemu evidence (`run.sh`)

`tests/mutation/run.sh [N_RANDOM=2000] [SEED=20261221]` does the following:

1. Re-assembles `*.s` with clang 18 and checks the result is byte-identical to the committed
   `*.o` (whose bytes the Lean atoms include).
2. Checks that `.text` is at offset 0x40.
3. Checks that `orig.s` is byte-identical to `kernels/spike_sum/sum.o`.
4. Links each object into `tests/spikes/harness_sum.c` and runs it under `qemu-aarch64` on
   `cases_ce.txt` and on seeded random arrays (`n ≥ 1`; m2 faults on `n = 0`).
5. Compares the result bits with the Lean model `sumModel` (`tests/spikes/SumModel.lean`).

Output of the last run (qemu 8.2.2, not hardware):

```
orig.s re-assembles to kernels/spike_sum/sum.o .text (byte-identical)
counterexamples (cases_ce.txt): input | sumModel | orig | m1_fsub m2_nminus1 m3_swap m4_wrongreg
3 3f800000 40000000 40400000|40c00000|40c00000|c0c00000 40400000 40c00000 00000000
2 7fc00001 7fc00002|7fc00001|7fc00001|7fc00001 7fc00001 7fc00002 00000000
3 3f800000 33800000 33800000|3f800000|3f800000|bf800000 3f800000 3f800000 00000000
1 80000000|00000000|00000000|00000000 00000000 00000000 00000000
orig == sumModel on all counterexamples
orig == sumModel on 1999 random arrays
m1_fsub: differs from sumModel on 1796 / 1999 random arrays
m2_nminus1: differs from sumModel on 1375 / 1999 random arrays
m3_swap: differs from sumModel on 29 / 1999 random arrays
m4_wrongreg: differs from sumModel on 1995 / 1999 random arrays
```

The qemu values on the counterexamples agree with the kernel-evaluated runs. m3 differs on only
29 of the 1999 random arrays. In every one of them, a single addition has two NaN operands with
different payloads. In 28 cases both NaNs are inputs. In one case the accumulator holds the
default NaN produced by `-inf + inf` and a NaN input comes later.

## Takeaway

The bit-exact T1 statement kills all six mutants. The real-number end-to-end statement kills
only the three that change the value beyond the error bound (m1, m2, m4). Reordering (M5), the
−0 start (M6) and NaN-payload order (m3) are all within its tolerance, by design. If those
properties matter, they must be specified at the T1 level.
