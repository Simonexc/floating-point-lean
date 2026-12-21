# Phase 0, item 0.4: binary-level spikes with AlphaProof Code's ProofLib

Session 2026-12-20/21 (VM). All four T1 theorems below are **proved**, with axioms
`[propext, Classical.choice, Quot.sound]` only (pinned by `lean/FPLean/Spikes/AxiomCheck.lean`),
no `sorry`/`native_decide`/`bv_decide`. Statements are PROPOSED (not approved).

## Results

| Spike | Binary | Theorem | Status | Wall-clock | Build attempts | Proof lines (non-blank) | Elaboration (proof module) | Peak RSS (lake build of module) |
|---|---|---|---|---|---|---|---|---|
| (a) `add` | `kernels/spike_add/add.o` (2 insns) | `FPLean.Spikes.Add.add_T1 : AddT1` | proved | ~3 min | 3 | 14 | ~0.15 s (+0.8 s imports) | 2.31 GB |
| (b) `sum`, all n | `kernels/spike_sum/sum.o` (7 insns, 1 loop) | `FPLean.Spikes.Sum.sum_T1 : SumT1` | proved | ~5 min (+1 min refactor) | 9 | 85 + 58 shared lemmas | ~0.6 s | 2.33 GB |
| (c1) unroll pragma | `kernels/spike_sum_unroll2/sum_unroll2.o` (22 insns) | `FPLean.Spikes.SumUnroll2.sumUnroll2_T1 : SumUnroll2T1` | proved | ~4.5 min | ~18 | 198 | ~1.6 s | 2.35 GB |
| (c2) `-mcpu=neoverse-n2` | `kernels/spike_sum_n2/sum_n2.o` (37 insns, 2 loops) | `FPLean.Spikes.SumN2.sumN2_T1 : SumN2T1` | proved | ~6.7 min | ~16 | 281 | ~4.1 s | 2.41 GB |

- Wall-clock is from `date`/file mtimes, excluding the one-off ProofLib build (`lake build ProofLib
  ProofLibArm64V4`: 10 min 20 s, peak RSS 5.6 GB). Peak RSS is dominated by loading ProofLib's
  `.olean`s (~2.3 GB for an empty file importing `ProofLib`); the proofs themselves add <0.1 GB.
- Tokens (rough, this agent's whole session incl. reading ProofLib docs): ~0.25 M context tokens;
  per proof incremental ≈ add 10k, sum 35k, unroll2 45k, n2 70k. Not metered precisely.
- Attempts = `lake build` iterations of the proof module until green (exploratory `trace_state`
  builds included).

## Statements (one line each; full text in the `Spec*.lean` files)

- `AddT1 := ∀ onExit pl a b, AbiCallOk onExit (pl.atomAddr addAtom.id) (CodeAtomLoaded addAtom pl) (addSpec a b)`,
  `addSpec a b`: stackNeed 0; pre `⌜v0[31:0] = a ∧ v1[31:0] = b⌝`; post `⌜v0' = zeroExtend 128 (fpAdd fpFormat32 .RNE a b).1 ∧ fpsr' = fpsr ||| (fpAdd fpFormat32 .RNE a b).2⌝`.
- `SumT1 := ∀ onExit pl xs x dq, AbiCallOk onExit (pl.atomAddr sumAtom.id) (CodeAtomLoaded sumAtom pl) (sumSpec xs x dq)`,
  `sumSpec xs x dq`: stackNeed 0; pre `⌜x0 = x ∧ x1 = ofNat xs.length ∧ x.toNat + 4·len ≤ 2^64⌝ ∗ ptsTo x dq (floatBytes xs)`;
  post `⌜v0' = zeroExtend 128 (sumModel xs) ∧ fpsr' = fpsr ||| sumFlags xs⌝ ∗ ptsTo x dq (floatBytes xs)`.
- `SumUnroll2T1`, `SumN2T1`: the same `sumSpec`, with the atom of the respective binary.
- Model (`lean/FPLean/Spikes/Sum/SpecModel.lean`): `sumModel xs = xs.foldl (fun s x => (fpAdd fpFormat32 .RNE s x).1) 0#32`
  (left fold from +0, C source order); `sumFlags xs` = OR of the step flags; `floatBytes xs = xs.flatMap leBytes32`.

What `AbiCallOk` (ProofLib `Logic/ABI.lean`, AAPCS64, `.sysv`) gives, for every 16-byte-aligned
entry register file `rb` and every caller stack capacity: total-correctness `Reaches` from the
entry PC to `pc' = rb.x30` with `CalleeSavedPreserved rb rb'` (x19–x29, sp, low 64 bits of
v8–v15), the caller's `StackBelow rb.sp cap` returned, and the spec post. Because `onExit` is
universally quantified, the function can neither exit the process nor fault. "Memory unchanged"
is the separation-logic frame: the precondition owns only the (read-only, any fraction `dq`)
buffer, the stack below `sp`, and the registers, so all other memory is untouched; the buffer is
returned with the same bytes. The buffer/stack disjointness is implied by `∗`. `FPCR` is not
modelled: AlphaProof's trusted ISA fixes `FPCR = 0` (RNE, FZ = 0, DN = 0, AH = 0).

## How (ProofLib workflow used)

- Layer: ProofLib V1 / AtomSep (`AbiCallOk`, `sym_open_inv`, `sym_steps!`, `sym_branch`, `sym_ret`,
  `sep_rw`), as in `ProofLib/Testing/StepperAndFpTests.lean`, `Wave0Tests.lean` and the
  SymExec README templates. The V2/V5 decompilation workflows need the Rust `arm64-decompile` /
  `elf2lean` tools (no cargo on the VM) and would be overkill for 2–37 instruction leaves.
- Code atoms: `CodeAtom` with `bytes := include_bytes% "<committed .o>" 0x40 <size>` (same atom
  format `elf2lean` emits), plus an `rfl` theorem pinning the instruction words.
  `tests/spikes/check_atoms.sh` checks with `llvm-readelf` that `.text` is at that offset/size,
  that the function symbol is `.text+0` covering all of `.text`, and that there are no `.text`
  relocations. This ELF-symbol→bytes link is script-checked, not kernel-checked.
- Loops over symbolic `n`: induction on the remaining trip count; the invariant is stated on a
  register file `{ rb0 with x0 := …, x1 := …, pstate := p, fpsr := f, simd := { rb0.simd with v0 := s, … } }`
  so callee-saved preservation is by construction and the IH applies by unification.
  Memory reads use ProofLib's symbolic-offset `readSlice` stepping on the whole buffer; the
  only pure lemma needed is `readSlice_floatBytes` (word at `4i` = `xs[i]`) plus `take (i+1)` fold lemmas.

## Proof-repair measurements (c)

- `-O1` vs `-O2` (and `-O3`, `-Os`, `-O2 -funroll-loops`): **byte-identical** `.o` for `sum.c` with
  clang 18 on the generic target, so the proof carries over with zero changes (checked by
  `kernels/build.sh`). Not an informative repair test; hence two more variants.
- (c1) `#pragma clang loop unroll_count(2)`: reused unchanged the spec (`sumSpec`, `sumModel`),
  `Sum/Lemmas.lean` (58 lines) and the proof pattern; the 198-line proof is new text (40 lines
  identical to `Sum/Proof.lean`; diff +187/−66). New lemmas: splitting the 8-byte `ldp` read,
  `lsl #2` offsets, `and x9, x1, #~1` (bit-level `Nat.testBit` proof), `tbz` parity, two-step
  fold lemmas. ~4.5 min, ~18 builds.
- (c2) `-mcpu=neoverse-n2` (same source; realistic for the CI runner): 4-way unrolled loop with
  two `ldp`, negative counter, `nop` padding, remainder loop. Reused the spec, `Sum/Lemmas`, the
  (c1) helper lemmas, and the `-O2` loop proof almost verbatim for the remainder loop (73 lines
  identical to `Sum/Proof.lean`). 281 lines, ~6.7 min, ~16 builds.
- Takeaway: with this toolchain a code-shape change costs a new proof script of 2–3.5× the
  original, written in minutes; the spec and the IEEE/memory lemma layer are fully reused.
  Nothing in the statement had to change.

## Framework gaps found (with workarounds)

1. **Negative immediate offsets under a symbolic base** (`ldp s1, s2, [x11, #-8]`): the stepper
   normalizes the address to `x + ofNat (16j + 8 + 18446744073709551608)` (no reduction mod 2^64)
   and the symbolic `readSlice` bound `off + 8 ≤ len` is then false, so `sym_steps!` fails with
   "no readable ptsTo … covering address". Workaround (`SumN2/Proof.lean`, `split4`): `sep_rw`
   the buffer into four `ptsTo` chunks whose bases are syntactically the stepper's normal forms,
   step, then `sep_rw [← split4 …]`. The automatic fallback planner would need the Rust `bv-smt`
   binary (not built here).
2. **`lake env lean` and `lake exe axiom_audit` cannot import any ProofLib-based module**: the
   `prooflib-core` and `prooflib-arm64` packages each build part of `ProofLib.*` into their own
   directory, and a flat `LEAN_PATH` resolves `ProofLib` to the wrong one ("object file
   …/ProofLib/Core/.lake/build/lib/lean/ProofLib.olean does not exist"). `lake build <module>`
   works (it passes an explicit module map). Consequence: `ci/AxiomAudit.lean` will fail as soon
   as `lean/FPLean.lean` imports a ProofLib-based module. Interim gate:
   `lean/FPLean/Spikes/AxiomCheck.lean` (`#guard_msgs` on `#print axioms`, fails the build on change).
3. Minor: `@[expose]` is a no-op outside `module` files; Mathlib tactics (`norm_num`,
   `interval_cases`) are not in scope in files importing only ProofLib (used `decide`/`omega`/`bv_omega`).

## Sanity check before proving (qemu, not hardware)

`tests/spikes/run_qemu_sanity.sh`: the committed objects linked into static aarch64 harnesses,
run under qemu-aarch64 8.2.2 with FPCR = 0 and FPSR cleared, compared bit-exactly (result and
FPSR[7:0]) to the Lean model: `add` 5,729 operand pairs (directed edge cases × edge cases + random)
vs `fpAdd fpFormat32 .RNE` (`cosim_model`); `sum`, `sum_unroll2`, `sum_n2` 3,001 arrays each
(n from 0 to 199, random bit patterns, uniform values, NaN/inf/subnormal mixes) vs `sumModel`/`sumFlags`
(the exact spec definitions). All match. Mutation check: changing the `sum` spec to
`sumModel xs.reverse` makes `sum_T1` fail to build.

## Not done / open

- Hardware (runner) run of the spike binaries: only qemu here (`fadd` itself is already
  hardware-cosimmed in `tests/fp_cosim`).
- Lifting `AbiCallOk` to whole-process `ElfRunsTo` (ProofLib `Process/`), and a kernel-checked
  ELF parser link from symbol to bytes.
- Non-vacuity witnesses for the specs (Phase 1 item 4).
- Bridge T1 → real-number error bound (T2) is Phase 1.

## Files

- Kernels: `kernels/build.sh`, `kernels/spike_{add,sum,sum_unroll2,sum_n2}/{*.c,*.o,*.o.dis,BUILD.md}`.
- Lean: `lean/FPLean/Spikes/Add/{Atoms,Spec,Proof}.lean`, `Sum/{Atoms,SpecModel,Spec,Lemmas,Proof}.lean`,
  `SumUnroll2/{Atoms,Spec,Proof}.lean`, `SumN2/{Atoms,Spec,Proof}.lean`, `AxiomCheck.lean`.
- Tests: `tests/spikes/{harness_add.c,harness_sum.c,gen_sum_cases.py,SumModel.lean,run_qemu_sanity.sh,check_atoms.sh}`.
