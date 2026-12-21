# Phase 1 spike: T1 for a NEON kernel (`fadd v.4s`) over the trusted `StepExt` semantics

Session 2026-12-20/21 (VM). This spike was requested by the review in
`reports/reviews/2026-12-21-fable-phase0.md` (§3, first bullet; §4, item 1).

**Result:** `FPLean.Spikes.VSum.vsum_T1 : VSumT1` is **proved for all `n`**, end to end, from the
binary to a trusted judgment over `StepExt`.
- Axioms: `[propext, Classical.choice, Quot.sound]`, pinned by `lean/FPLean/Spikes/VSum/AxiomCheck.lean`.
- No `sorry`, `native_decide` or `bv_decide`.
- The statement is PROPOSED (not approved).
- Route (a), segment-and-glue, works. Route (b), reusing ProofLib's tactics on a `StepExt` machine,
  is not viable at reasonable cost. Route (c), the vendor patch, is assessed below.

## 1. Kernel and model

- `kernels/spike_vsum/vsum.c` is NEON intrinsics:
  - a 4-lane `vaddq_f32` loop;
  - a fold `((l0+l1)+l2)+l3`;
  - a scalar tail.
- `vsum.o` is built with `clang -O2 --target=aarch64-linux-gnu` (clang 18.1.3). It has 56
  instructions, 224 bytes, and no relocations.
  - `fadd v0.4s, v0.4s, v1.4s` sits at `+0x30` in the loop `0x20–0x38`.
  - The rest of the layout is in `kernels/spike_vsum/BUILD.md`.
  - `kernels/build.sh --check` and `tests/spikes/check_atoms.sh` are green.
- The IEEE model is `FPLean.Spikes.VSum.SpecModel`. Every addition is `fpAdd fpFormat32 .RNE`.
  - `laneAcc` folds `chunkStep` over the chunks. Each lane does `add32 lane xs[4j+e]`, and the FPSR
    flags are OR-ed.
  - `laneFold` follows the **binary's** operand order (see the finding below).
  - The tail is the same `sumStep` as `spike_sum`.
  - `vsumModel` and `vsumFlags` are the result and the cumulative flags.
- **Finding: clang commutes the fold operands.** It emits `faddp s1, v0.2s` (giving `l0+l1`), then
  `fadd s1, s2, s1` (`l2 + p`), then `fadd s0, s0, s1` (`l3 + q`).
  - IEEE addition is commutative except in which NaN payload is returned when both operands are
    NaN. So the binary is **not** bit-identical to the C source order on NaN inputs.
  - qemu confirms this:
    - the binary-order model matches on all 5001 arrays;
    - the C-order model differs on 486 NaN-heavy arrays.
  - For the flagship, the model must be read off the binary's operand order, not the source.
    Alternatively, T1 must be stated modulo NaN payload. That would be a statement change for the
    owner to decide.
- qemu sanity check: `tests/spikes/run_qemu_sanity.sh` (vsum section, NV=5000) runs `harness_vsum.c`
  under `qemu-aarch64` against `tests/spikes/VSumModel.lean` on 5001 random arrays from
  `gen_vsum_cases.py` (the sum distribution plus NaN-heavy arrays). Result: **5001/5001 match,
  bit-exact on both `v0` and FPSR**.

## 2. The theorem (one line each; full text in `Spec.lean`, which has no ProofLib import)

- `subroutineOkExt codeLoaded entry spec := ∀ x R s0, AapcsEntry s0 entry → WellFormedEntry s0 → codeLoaded s0.mem → (s0.mem ⊨ spec.pre x s0 ∗ R) → StepReachesExt Program.pureMem (SubroutineOutcome spec x R s0) s0`.
  - This is the text of `Specs.Dsl.subroutine_ok`, with `StepReaches` replaced by the trusted
    `StepReachesExt`.
- `VSumT1 := ∀ xs entry, EntryOk entry → subroutineOkExt (CodeAt vsumCodeBytes entry) entry (vsumDslSpec xs)`.
  - `vsumDslSpec xs`:
    - pre: `x0 = x ∧ x1 = n ∧ x + 4n ≤ 2^64` and `pointsToBytes x (floatBytes xs)`;
    - post: `v0 = zeroExtend 128 (vsumModel xs) ∧ FPSR = FPSR₀ ||| vsumFlags xs`, with the buffer
      unchanged.
  - `vsumCodeBytes` is the 56 literal words.
  - `EntryOk entry := entry % 4 = 0 ∧ entry + 224 ≤ 2^48`.
- What it gives: termination; return to `x30₀` with `sp` restored; x19–x29 and d8–d15 preserved;
  `s0 = model`; exact FPSR; the caller frame `R` intact. Panic, exit and OOM are excluded, so there
  is no fault.
- `vsum_T1 : VSumT1` is in `Proof.lean`.

## 3. Route comparison

### (a) Segment-and-glue at the `StepReachesExt` level: works, and is recommended

How it works:
- Each straight-line or loop piece **without** a vector FADD is proved with ProofLib's tactics as a
  `Reaches` segment.
  - It ends either at the next vector `FADD` (`+0x30`) or at `ret`.
  - Its post has the adequacy shape `∃ rb', ⌜VReg pc' rb'⌝ ∗ regsOwn rb' ∗ (CodeAtomLoaded ∗ ptsTo)`.
- `Reaches.ground_adequacy_stepReaches` turns each segment into an AlphaProof `StepReaches` from the
  concrete state.
- The new lemma `stepReachesExt_of_stepReaches_running` lifts that to `StepReachesExt`. It needs
  **no `NoExtAt` side condition**:
  - the segment's done-states are all `.Running`;
  - on a claimed word, every AlphaProof `Step` ends non-running (`base_step_not_running`).
  - So the adequacy run never sits on a vector FADD.
- At `+0x30`, `StepReachesExt.ext_step` executes the trusted `execFaddV4S`:
  - the fetched word comes from the code atom carried in the segment's post (`fetch_fadd_of_holds`);
  - the decode is by `decide`.
- ProofLib's ground resources transfer unchanged across the step (`groundHoldsAt_congr`): FADD only
  touches `v0`, `pc` and FPSR.
- The next segment then restarts with `ctx := emp`, using affinity.
- The loop is an induction on the number of remaining vector iterations at the `StepReachesExt`
  level (`vsum_cont`, using `StepReachesExt.trans`).

Segments for `vsum`:
- A: entry → `+0x30` or `ret`.
- B: `+0x34` → `+0x30` or `ret`. This is used for every iteration; the fold and tail are included.

| File | Content | Non-blank lines | Reusable for flagship |
|---|---|---|---|
| `Glue.lean` | `stepReachesExt_of_stepReaches_running`, `groundHoldsAt_congr`, `groundHoldsAt_wf`, `fetchWord_of_codeAt`, `execFaddV4S` frame/register lemmas | 139 | yes, all of it |
| `Proof.lean` | `seg_ext` (adequacy→Ext), `ret_outcome`, code-context lemmas, `faddV4S_chunk`, `loop_step`, `vsum_cont`, `vsum_T1` | 232 | ~140 generic, ~90 vsum-specific |
| `Segments.lean` | `vsum_tail_loop`, `vsum_fold`, `vsum_segA`, `vsum_segB`, loop invariants | 292 | pattern only |
| `Lemmas.lean` | lane extraction (`faddp`/`mov s, v.s[k]` forms), chunk lanes (`ldr q` = `xs[4j..4j+3]`), FP rfl lemmas | 127 | yes, mostly |
| `Spec.lean` + `SpecModel.lean` + `Atoms.lean` + `AxiomCheck.lean` | statement, model, atom | 181 | pattern |

### (b) Reuse ProofLib's `CoreGeneric.Reaches` and `sym_*` with a `StepExt`-based `LinuxModelArch`: not viable

- `CoreGeneric.Reaches A` is generic in a `Machine` plus `MachineOpLaws` plus `LinuxModelArch`. All
  of these would need a new instance whose `step` is `StepExt`, re-proving the op laws and
  adequacy.
- **None of the tactics would survive.**
  - Every instruction rule that `sym_steps`, `sym_branch` and `sym_ret` apply is proved against
    `arm64ModelArch`, not generically. That includes the stepper's `execInstPure`/`decode`
    unfolding, `BlockChunk`, the `V4`/`V5` rule sets and the decode cache.
  - `ExecAt` appears in **negative** position in `Reaches` (`P ⊢ ExecAt post → P ⊢ ExecAt pc`), so a
    proof for one machine cannot be transported to another by monotonicity.
- The assertion language (`SepPropCore arm64LinuxCpuView`) could be shared, but the program logic
  could not.
- Cost estimate: weeks. It amounts to re-instantiating a large part of ProofLib's `Logic` and
  `SymExec` for a second machine, and it touches vendor-internal structure.
- Not attempted beyond reading the code.

### (c) Minimal vendor-fork patch that un-rejects `fadd v.4s`: assessed only, not implemented

**Where.**
- `vendor/code-verification/arm64-semantics/AsmCore/Pure/SimdOps.lean`, `evalSimdThreeSameExt`
  (around lines 428–527). The final `else` maps `simdThreeSameFpMnemonic u size opcode` to
  `.error "… vector FP not modeled in Arm64/Trusted/ISA"` (line 525).
- FADD.4S has `opcode = 11010`, `u = 0`, `size = 0x`, `q = 1`. A branch before the error,
  `zipSimdLanes q 32 vn vm (fun a b => (fpAdd fpFormat32 .RNE a b).1)`, would take about 6 lines.
- FPSR cumulative flags need the second channel: `evalSimdThreeSameExtSatFlags` in
  `Arm64/Trusted/ISA/Eval.lean:896`, applied through `applySimdSatResult` at
  `Eval.lean:1826–1831`. That is about 6 more lines, returning the OR of the 4 lanes' `fpAdd` flags.
  `applySimdSatResult` (`Eval.lean:784`) does OR an arbitrary flag word into FPSR (`orFpsr`). It
  remains to check which `Eval.lean` branch dispatches `opcode = 11010, q = 1` to
  `evalSimdThreeSameExt` along with its flags.
- FADDA (SVE, for the flagship) would need a corresponding branch in the SVE decode/exec
  (`Arm64/Trusted/ISA/SveDecode.lean` and its evaluator). That is about 20–30 lines, plus the
  predicate/Z-register reads.
- Estimate: **~15 lines for FADD.4S, ~40 with FADDA**, in two or three vendor files under
  `Arm64/Trusted/ISA` and `AsmCore/Pure`.

**Trust implications.**
- These files *are* AlphaProof's T-2 semantics, the trusted ISA. The patch changes the trusted base
  itself instead of adding a small, separate T-3 extension:
  - the pin in `VERSIONS.md` no longer describes upstream;
  - every ProofLib theorem must be rebuilt against the fork (10+ min, 5.6 GB RSS);
  - `physMemInv_simdThreeSame` and similar must still go through;
  - the hardware co-simulation that validates T-2 would need re-running for the new branch.
  - It also gives up AlphaProof's own statement that vector FP is out of scope.
- ProofLib's stepper would then reach `evalSimdThreeSameExt` with an FP lane function. Two things
  are unverified:
  - whether `tryStepExtSimdPure?` (`ProofLib/SymExec/BlockChunk.lean:1169`) can reduce it to a
    usable form;
  - the elaboration cost of `fpAdd` under `whnf`/`decide`.
  - Expect **new stepper simp lemmas**: about a day of work, with risk.
- Benefit: the whole kernel, including the vector FADDs, would be a single `Reaches` proof with
  no glue.
- Cost: a forked trusted base. In route (a), by contrast, the only added trust is the 173-line
  `Trusted/ISAExt.lean`, already co-simulated on hardware (4×10^7 cases, commit `c9a7996`).

**Recommendation: keep (a).**
- (c) trades a small, isolated, co-simulated T-3 for edits to T-2 and a rebuild of the entire
  ProofLib.
- (a) has now been shown to cost about 140 lines of reusable glue plus per-kernel segments.

## 4. Recommendation for the flagship (369 instructions, 72 vector FADDs, 1 FADDA)

- Use route (a), with the glue from this spike generalised once:
  - `seg_ext`;
  - `ext_step` + `fetch` from `CodeAtomLoaded` + `groundHoldsAt_congr` for an arbitrary vector
    FADD `(rm, rn, rd)`;
  - a corresponding `execFaddaS` step lemma.
- The segment count is driven by **distinct code positions** of vector FADDs, not by dynamic
  count:
  - a vector FADD inside a loop body costs one segment per position;
  - straight-line FADDs can share one segment-glue step each.
  - With 72 FADDs, expect up to ~73 segment boundaries. If they are unrolled straight-line runs,
    the glue between them is mechanical and should be generated by a small tactic/macro: "run
    `sym_steps to <next FADD>`, apply `ext_step`, re-enter".
- Main cost driver: the pure register state at each boundary has to be named (`VReg`/`LoopAt` in
  this spike). In this spike that was a large share of the build attempts (not separately
  metered): generalising registers into variables with equations so that `refine` does not time
  out.
  - For the flagship, use one `VReg` per boundary position, indexed by an enum, and one generic
    "segment end ⇒ next segment pre" lemma.
- FADDA occurs once, so one extra boundary.
- Rough cost: 2–4 agent-days for the flagship T1, dominated by the segment proofs themselves
  (369 instructions of `sym_steps`), not the glue.

## 5. Costs (this spike)

- Wall clock: ~1 h 40 min (23:37 → ~01:15 UTC), including reading ProofLib's adequacy and route (b)
  code (~25 min) and the qemu harness.
- Attempts: ~145 Lean build or check invocations in total (`lake build FPLean.Spikes.VSum.X` /
  `lake env lean`), most of them exploratory `trace_state` builds while writing the segments.
- Tokens:
  - ~185k output tokens;
  - ~0.5M uncached input tokens;
  - plus cached context reads (metered from the session transcript, approximate).
- Proof lines (non-blank): 961 in `lean/FPLean/Spikes/VSum/`.
  - Of these, ~280 are reusable glue/lemmas and ~290 are segment proofs.
  - The other 181 lines are spec, model and atom.
- Elaboration and peak RSS (`/usr/bin/time -v lake build FPLean.Spikes.VSum.<M>`, logs in
  `.lake/work/vsum/`):

  | Module | Lean elaboration | Wall | Peak RSS |
  |---|---|---|---|
  | Spec | 0.8 s | 1.8 s | 1.69 GB |
  | Atoms | 0.9 s | 1.9 s | 2.33 GB |
  | Lemmas | 1.1 s | 2.1 s | 2.33 GB |
  | Glue | 1.0 s | 2.0 s | 2.34 GB |
  | Segments | 2.3 s | 3.2 s | 2.37 GB |
  | Proof | 1.2 s | 2.2 s | 2.39 GB |
  | AxiomCheck | 0.7 s | 1.6 s | 2.32 GB |

  RSS is dominated by loading ProofLib's `.olean`s (~2.3 GB).

## 6. Pitfalls met (useful for the flagship)

- `refine ih …` and `rfl` time out when unifying stepper-produced registers (`ofNat (r+2) - 1`)
  against the invariant's form (`ofNat (r+1)`).
  - Generalise the changed registers into variables with equation hypotheses (proved by
    `bv_omega`).
  - `LoopAt` keeps the FPSR and accumulator as existentials with equations for the same reason.
- `simp` on `MachineRegs.ofState (execFaddV4S …)` times out; `rfl` works.
- Some literal forms (`evalFp2Op32 (2#4)`) are not rewritten by `simp only` but close by `rfl`.
- `sym_steps` must be `sym_steps!` when the `ldr q` address is an `ofNat` sum that it cannot match
  syntactically against `ptsTo`'s base.
- `codeAtomRealizesSlice` for a 224-byte atom at a symbolic address closes by `rfl` (0.2 s), not
  `decide`.

## 7. Open points and proposals (not done, by the rules)

- **Non-vacuity witness** for `VSumT1` (a concrete `s0` satisfying the hypotheses), as
  `Skeleton/Witness.lean` does for `sum`: not done. It should be mechanical, reusing that
  construction.
- `lean/FPLean.lean` (root imports, which I must not edit): proposed addition
  `import FPLean.Spikes.VSum.AxiomCheck`. This pulls in `Proof`, `Segments`, `Glue`, `Lemmas`,
  `Atoms`, `Spec` and `SpecModel`.
- `TRUSTED.md` (must not edit): proposed addition. `FPLean.Spikes.VSum.Spec` (PROPOSED) defines
  `subroutineOkExt`, the trusted judgment for kernels that contain T-3 instructions, as a literal
  copy of `Specs.Dsl.subroutine_ok` with `StepReaches` replaced by `StepReachesExt`. It would need
  review and approval in the same way as `Skeleton/SpecTrusted.lean`.
- The `C-order` versus binary-order NaN payload finding (§1) should be recorded in `LOG.md` and
  taken into account in the flagship contract.
