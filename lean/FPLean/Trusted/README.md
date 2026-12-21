# `FPLean.Trusted`: our additions to the trusted base

Everything in `lean/FPLean/Trusted/*.lean` (not `Proofs/`) is **trusted**: definitions with no
proof obligations, believed because they transcribe Arm ASL and are tested against hardware. Keep it
small, theorem-free and obviously faithful. Proofs about it live in `Proofs/` and are untrusted.

## `ISAExt.lean`: vector `FADD .4S` and SVE `FADDA .S`

### Why

The flagship `torch.sum` kernel (`vectorized_inner_sum`, DEFAULT and SVE128 variants in
`libtorch_cpu.so` 2.16.0) uses two FP forms that AlphaProof Code's model (`vendor/code-verification`,
pinned, never edited) does not execute:

| Form | Encoding | AlphaProof |
|---|---|---|
| `FADD <Vd>.4S, <Vn>.4S, <Vm>.4S` | `w[31:21] = 01001110001`, `w[15:10] = 110101` (`w &&& 0xFFE0FC00 = 0x4E20D400`) | decodes to `simdThreeSame true false 0 rm 0x1a rn rd`; evaluation sets `.Exception "unsupported AdvSIMD: … vector FP not modeled"` |
| `FADDA <Sdn>, <Pg>, <Sdn>, <Zm>.S` | `w[31:13] = 0110010110011000001` (`w &&& 0xFFFFE000 = 0x65982000`) | `decode = none`, so `Step.halt_unmapped` (status `.Halted`) |

### Design

AlphaProof's `CpuProgram` has no instruction-semantics parameter (its only field is the `SVC`
relation), `Step` is a closed inductive over `decode`/`execInstPure`, and ProofLib's `Reaches`,
`AbiCallOk` and `sym_*` tactics are fixed to `Step Program.pureMem` (via `arm64ModelArch`). There is
no hook to refine. So the extension is a separate, explicitly larger relation:

- `decodeExt : BitVec 32 → Option ExtInstr` claims exactly the words above (proved:
  `decodeExt_eq_some_faddV4S_iff`, `decodeExt_eq_some_faddaS_iff`).
- `execExt` gives them ASL semantics built only from AlphaProof's own pieces: `fpAdd fpFormat32 .RNE`
  (the function AlphaProof's scalar `FADD <Sd>` executes through `fp2Op fpFormat32 2`), its register
  accessors (`readVReg128`, `writeVReg128`, `readVReg32`, `writeVReg32`, `readZReg`, `readPReg`), its
  predicate/element helpers (`Sve.activePredElem`, `Sve.getZElem`, `SveElemSize.lanes`) and its
  `orFpsr`/`advancePC`. FPSR flags: one `orFpsr` of the OR of every `FPAdd`'s flags, exactly as
  AlphaProof's scalar `FADD`, `FADDP` and SVE `FADDV` do.
  - `FADD .4S` (ASL `FADD (vector)`, `pair = FALSE`): lane `e` of `Vd` is
    `FPAdd(Elem[Vn,e], Elem[Vm,e])` for `e = 0..3`; `V[d,128]` write (clears `Z[d]` above 128).
  - `FADDA .S` (ASL `FADDA`): `result = V[dn,32]`; for `e = 0 .. VL/32 - 1`, if predicate bit
    `4e` of `P[g]` is set, `result = FPAdd(result, Elem[Z[m], e])`; inactive elements are skipped;
    `V[dn,32] = result` (zero-extends to 128, clears `Z[dn]` above 128). General VL.
- `StepExt prog` has two constructors: `base` = AlphaProof's `Step prog` on any state whose fetched
  word is not claimed (`NoExtAt`), and `ext` = `execExt` on a running state whose fetched word is
  claimed (same alignment/executability conditions as `CpuProgram.fetchMem`, via `fetchWord`).
  `StepsExt` and `StepReachesExt` are the closures, copied from `Arm64.Steps`/`Arm64.StepReaches`.

### Trust argument

1. **Small and literal.** About 60 lines of definitions; each function cites the ASL it transcribes,
   uses only AlphaProof primitives already in the trusted base (T-2), and no new FP arithmetic.
2. **Conservative over AlphaProof** (proved, `Proofs/`):
   - `stepExt_iff_step`: off the claimed words `StepExt = Step`.
   - `base_step_not_running` (`Proofs/ISAExtDecode.lean`, decoder facts by `decide +kernel` over
     all 8192 + 32768 claimed words): on a claimed word every AlphaProof `Step` ends in `.Halted` or
     `.Exception`. So the extension only gives meaning to transitions where AlphaProof's model had
     already stopped; it cannot change any behaviour AlphaProof models as running.
   - `stepExt_iff_of_ext`: on claimed words `StepExt` is deterministic.
3. **Sanity of the semantics** (proved): `execFaddV4S_lane` (lane `e` = `fpAdd` of lanes `e`),
   `execFaddV4S_fpsr_pc`, `faddaLoop_eq_foldl` (FADDA = left fold of `fpAdd` over the active indices
   in increasing order), `execFaddaS_allActive_vl128`.
4. **Hardware cosim** (`tests/fp_cosim/`, `ci/arm/fp_cosim.sh`): the model is executed through the
   same dispatch as `StepExt` (`decodeExt`/`execExt`, else AlphaProof `decode`/`execInstPure`) on
   10^7 generated cases per form (TestFloat-style directed + seeded random; full 128-bit destination
   register and full FPSR compared), against real AArch64 hardware (GitHub ARM runner: Neoverse-N2 in run 50773983031, Neoverse-V3 in
   run 50772885339, 0 mismatches on both).

### What is NOT covered (do not rely on it)

- `FPCR ≠ 0`: same assumption as AlphaProof (T-2). `hw.c` checks `FPCR = 0` at run time.
- Other arrangements (`.2S`, `.2D`, `.8H`), `FSUB`, `FADDP (vector)`, `FADDA .H/.D`: not claimed;
  they still fault/halt as in AlphaProof.
- VL ≠ 128 for `FADDA`: the definition is VL-generic, but hardware cosim runs at VL = 128 only.
- Process- and trace-level semantics are not extended: `Arm64.StepsTrace`/`StepReachesTrace`
  (effect traces, `FEAT_DIT` data-independent-timing effects), `AsmCore.Process.Machine`,
  `ElfRunsTo`, ProofLib's `Reaches`/`AbiCallOk`/`sym_*`. A theorem about code containing these
  instructions must be stated with `StepsExt`/`StepReachesExt`.

### How to use it in proofs

Prove the segments between extension instructions with ProofLib/AlphaProof at the `Arm64.Step`
level, move them to `StepReachesExt` with `stepReachesExt_of_stepReaches` (needs `NoExtAt` on every
not-yet-done state of the segment), cross each extension instruction with `StepReachesExt.ext_step`
and chain with `StepReachesExt.trans`. Open (Phase 2): ProofLib's `Reaches`/`AbiCallOk` are
separation-logic judgments over `Step Program.pureMem`; turning a ProofLib `Reaches` result into an
`Arm64.StepReaches` fact needs ProofLib's adequacy theorems and has not been tried here.

### Draft `TRUSTED.md` row

| # | What | Why trusted | Backed by | Status |
|---|---|---|---|---|
| T-3 | ISA extension `lean/FPLean/Trusted/ISAExt.lean`: `decodeExt`, `execExt`, `StepExt`/`StepsExt`/`StepReachesExt` for `FADD <Vd>.4S, <Vn>.4S, <Vm>.4S` and SVE `FADDA <Sdn>, <Pg>, <Sdn>, <Zm>.S` (both rejected by T-2) | Transcribes Arm ASL (`FADD (vector)`, `FADDA`) using only T-2's `fpAdd fpFormat32 .RNE`, state accessors and `orFpsr`; same `FPCR = 0` assumption as T-2. Proved conservative over T-2 (`stepExt_iff_step`, `base_step_not_running`) | `tests/fp_cosim` via `ci/arm/fp_cosim.sh`: 10^7 directed + random cases per form, full V0 (128 bits) and FPSR vs Neoverse-N2 (SVE VL = 128) | QEMU: 0 mismatches; hardware: 0 mismatches on Neoverse-N2 (run 50773983031) and Neoverse-V3 (run 50772885339) |

and amend T-2's "Backed by"/"Status" with: scalar `FADD s` and `FADDP s, v.2s` now also run in
`ci/arm/fp_cosim.sh` (10^7 cases each, full V0 + FPSR).

## `Judgment.lean` (T-8)

The single trusted definition of `subroutineOkExt`: AlphaProof's `Specs.Dsl.subroutine_ok` over
`StepReachesExt`, with an entry invariant. Both the `vsum` spike (`entryInv := fun _ => True`) and the
flagship draft (`entryInv := VL128`) use it; there is no other copy.
