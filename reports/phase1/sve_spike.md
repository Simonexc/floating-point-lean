# Phase 1 spike: SVE state across ProofLib segments, and the predicated SVE128 tail as a full-state block

Session 2026-12-21 (VM). This is item 6 of `tasks/CP1_FIXES.md`, and the evidence for owner
decision 3 (the T1 route, `reports/reviews/2026-12-21-astra-checkpoint1.md` §S5).

**Result: (a), (b) and (c) are all proved.** No goal is open.

- Axioms are `[propext, Classical.choice, Quot.sound]`, pinned by
  `lean/FPLean/Spikes/SveTail/AxiomCheck.lean`.
- No `sorry`, `admit`, `native_decide`, `bv_decide`, `implemented_by`, `extern` or `axiom`
  declaration.
- The statement `lean/FPLean/Spikes/SveTail/Spec.lean` is **PROPOSED (not approved)**.
- Nothing in `vendor/`, `lean/FPLean.lean` or `ci/` was edited.

## 1. What was proved

All files are under `lean/FPLean/Spikes/SveTail/`: 1,407 lines in total, including the
statement, docs and the axiom gate.

### (a) `VlPreserve.lean` (371 lines): VL survives any prefix

This is general and needs no ProofLib.

- **`execInstPure_vlLen`** (l. 270): every decoded instruction, SVE included, leaves `sve.vlLen`
  unchanged.
  - The proof covers the whole `Instr` type.
  - The SVE groups (`execMemOrCtrl`, `execArith`, `execFp`) are handled by
    `cases op; unfold; split`.
- **`step_vlLen`** (l. 324) and **`stepExt_vlLen`** (l. 338): one step of `Arm64.Step` or of the
  trusted `StepExt` preserves `vlLen`.
  - The SVC rule `evalSvcRel` havocs `zHigh`, `pregs` and `ffr` but keeps `vlLen`.
  - FADD `.4S` and FADDA, the extension words, also keep it.
- **`StepReaches.with_vlLen`** (l. 347) and **`StepReachesExt.with_vlLen`** (l. 359): any
  `StepReaches[Ext] prog D s` strengthens to `… (fun t => D t ∧ t.sve.vlLen = s.sve.vlLen) s`.
  - This is the whole answer to "ProofLib forgets SVE state". `MachineRegs.ofState` drops `sve`
    (vendor `ProofLib/BV/Regs.lean:265`), so a ProofLib postcondition cannot mention VL.
  - VL is not needed in the postcondition: it is read off the segment's *start* state.
  - This works through `seg_ext` / `Reaches.ground_adequacy_stepReaches`, because both produce
    `StepReaches[Ext]`.
- **`execInstPure_pregs_of_not_sve`** (l. 303): non-SVE instructions keep `pregs` and `ffr`.
  - This does **not** lift to whole segments, because the SVC havoc changes them.
  - It is also **not needed**: the block re-establishes `P0` with its own `whilelo`, and `Z3`
    with `ld1w … p0/z`. So VL is the only SVE state that has to cross a segment boundary.

### (b) `Spec.lean` + `Lanes.lean` + `Block.lean`: the tail as a full-state `StepReachesExt` block

**Code.** `tailWords` is the 7 words at `0x33dc7a0..0x33dc7b8` of the SVE128
`vectorized_inner_sum<float>`; the exit is `0x33dc7bc`:

```
whilelo p0.s, xzr, x5
nop
L: ld1w {z3.s}, p0/z, [x6, x0, lsl #2]
add x0, x0, #4
fadda s2, p0, s2, z3.s
whilelo p0.s, x0, x5
b.ne L
```

The words are pinned by `Atoms.lean`, using `#guard`s over `include_str` of:

- `kernels/torch_sum/wheel/vis_float_SVE128.raw.s`: each word at its address, the `b.ne` target,
  and the exit line;
- `tests/fp_cosim/progs.txt`: the `tail` line, which is `d2800000` followed by the same 7 words.

A negative test was run: a changed word fails the build. No `.so` is committed, so the pin is
textual rather than `include_bytes%`.

**Statement, `Spec.lean:110` (`SveTailBlock`).** For every `prog`, `s`, `base`, `xs` and `acc`:

- `TailPre s base xs acc p` requires:
  - running, `pc = base`, `vlLen = 0` (VL = 128), the 7 words fetchable at `base`;
  - `x0 = 0`, `x5 = |xs|`, `x6 = p`, `|xs| ≤ 8`;
  - `canRead` and `read32 = xs[i]` at `p + 4i`;
  - `s2 = acc`.
- Under `TailPre`, `StepReachesExt prog (TailPost s base xs acc) s` holds.
- `TailPost` gives:
  - running, `pc = base + 0x1c` (the loop exit), `vlLen = 0`;
  - mem, os, `tpidrEl0`, `exclFails`, `dit` and `sp` unchanged;
  - **`V2 = zeroExtend (tailFold xs acc).1`**, the left fold of `fpAdd32F` from `acc`, which is
    exactly FADDA's order;
  - **`FPSR = FPSR₀ ||| (tailFold xs acc).2`**;
  - **`NZCV = {n:=0, z:=1, c:=1, v:=0}`**, i.e. the final `whilelo` with no active lane;
  - `x0 = 4` (if `|xs| ≤ 4`) or `8`;
  - every other X register unchanged, and every V register other than `V2` and `V3` unchanged.

`|xs| ≤ 8` covers the binary's remainder `≤ 7` (`Schedule.lean`: `vecSize − i < tailIlp = 2`) and
allows at most two iterations.

**Proof.** `sveTailBlock` is at `Block.lean:409`.

- `Tr` (l. 61) is a full-state tracking invariant: status, pc, the frame fields, `vlLen`, `P0`,
  the FPSR delta, NZCV, and `regs` / `vregs` as functions.
- Each instruction has a transformer:
  - `tr_wl` (l. 103);
  - `tr_nop`;
  - `tr_ld` (l. 204), via `Lanes.ld1w_go`, an induction over `Sve.execLd1Normal.go`;
  - `tr_add`;
  - `tr_fadda` (l. 270), via the trusted `faddaLoop_eq_foldl`;
  - `tr_bcond`.
- `iter` (l. 319) is one loop iteration. The main proof does entry → `whilelo` → `nop` → `iter`
  → `b.ne`, then either a second `iter` → `b.ne` (not taken) or the exit.
- The predicate and flag values come from small `decide` lemmas over `n < 9`: `wlP_0`, `wlP_4`,
  `wlPs_4_ne`, `wlPs_8_ne`, `wlPs_4_exit`, `wlPs_8_exit`. There was no memory blow-up; `Block`
  builds in about 2 s.
- Each step is a real `Arm64.Step` or `StepExt` step, through the vendor decoder plus
  `decodeExt`. `fadda` (word `0x65982062`) decodes to `none` in the vendor and to `.faddaS 0 3 2`
  in `decodeExt`; both are proved by `decide`.

### (c) `Reentry.lean` (223 lines): composition with ProofLib on both sides

- **`segment_then_tail`** (l. 41): a `StepReachesExt` prefix from `s0` with VL = 128, followed by
  the block, gives one `StepReachesExt`.
  - The prefix is for example a ProofLib segment turned into `StepReachesExt` with VSum's
    `seg_ext`.
  - VL comes from `with_vlLen`, not from the prefix's postcondition.
- **`tailPre_of_ground`** (l. 211): builds `TailPre` in ProofLib's vocabulary. Its inputs are:
  - `MachineRegs.ofState` equations for `x0`, `x5`, `x6` and `v2`;
  - `CodeAt tailBytes base`, from `codeAt_sound`, which gives `tailCode_of_codeAt`;
  - a read-only `ptsTo x .discarded (floatBytes xs) ∗ P` `GroundHoldsAt`, which gives
    `tailData_of_ptsTo` (byte-level → `canRead` + `read32`).
- **`ofState_tailPost`** (l. 64): ProofLib's register view at the exit is `tailRegs`, i.e. the
  entry view with `x0`, NZCV, FPSR, `V2` and `V3` updated.
- **`tail_then_segment`** (l. 106): the block, followed by **any ProofLib `Reaches` segment** from
  `pcAt base 7` with `regsOwn (tailRegs …)`, composes into one `StepReachesExt` from the block's
  entry.
  - The final predicate is exactly the one in ProofLib's
    `Reaches.ground_adequacy_stepReaches` (vendor `ProofLib/Logic/Core.lean:7132`).
  - The ground resources needed (`GroundHoldsAt`, heap match, frozen code, VA/signal invariants)
    are required at the **block entry** only.
  - They transfer to the exit through `groundHoldsAt_congr`, because the block changes none of
    mem, os, `tpidrEl0` or `exclFails`.
  - This mirrors `Spikes/VSum/Proof.lean:loop_step`.

### Build status

`lake build FPLean.Spikes.SveTail.AxiomCheck` is green with 0 errors and 0 warnings. Logs are in
`.lake/work/cp1_sve/build*.log`.

| Module | Build time | Note |
| --- | --- | --- |
| VlPreserve | 76 s | 1.35 GB RSS |
| Lanes | 0.6 s | |
| Spec | <1 s | |
| Block | 1.8 s | |
| Atoms | 0.2 s | |
| Reentry | 1.4 s | |
| AxiomCheck | 0.8 s | |

Peak RSS for the whole build was 2.3 GB.

## 2. What still blocks the flagship (precisely)

Nothing on the SVE side blocks T1. These items remain, and none is a research question:

1. **`ci/check_statements.sh` will fail.** The new statement file `Spikes/SveTail/Spec.lean`
   (first line `-- STATUS: PROPOSED`) is not yet in `ci/statements.sha256`. This spike was not
   allowed to touch `ci/`, so whoever merges must run `ci/check_statements.sh --update`.
2. **The block's two side conditions must come from the prefix segment** that ends at
   `0x33dc7a0`, which runs `mov x0,#0; add x6,…; sub x5,x3,x5`:
   - `x0 = 0`;
   - the remainder `x5 ≤ 8`, which is really `≤ 7` by the loop structure (`Schedule.lean`
     `vecInnerSum`).

   Both are ordinary ProofLib register facts, but the second needs the main-loop exit invariant.
3. **`tailData_of_ptsTo`** takes a `.discarded` (read-only) `ptsTo` on exactly the tail's
   sub-array.
   - The flagship holds one `ptsTo` on the whole input.
   - It needs a split lemma, `floatBytes (xs.take k ++ xs.drop k)` into two adjacent `ptsTo`s,
     or a `tailData` variant with an offset.
   - This is routine; ProofLib has `ptsTo` split/append lemmas.
4. **`VL128` is an entry hypothesis of the contract** (`Kernels/TorchSum/SpecV2.lean:297`) and is
   threaded through `with_vlLen`. It cannot be dropped: `whilelo`/`ld1w`/`fadda` depend on VL.
   - For other VLs the block's statement is false as written, since lane counts and iteration
     counts change.

## 3. Costs of this spike

- **Wall-clock:** 08:51 → about 09:50 UTC, roughly **1 h 00 min** of agent time. That is well
  under the 6 h time-box.
- **Attempts:** about **65 Lean invocations**, `lake env lean` plus `lake build`. About 45 of them
  went into `VlPreserve`, mostly whole-ISA case analysis that hit simp step limits, plus one
  kernel type-mismatch from `split`. About 20 went into `Block`, `Reentry` and `Atoms`.
- **Tokens:** roughly 250–350 k tokens of context processed, with one context compaction. Output
  tokens were on the order of 60–80 k. These are approximate; the harness does not report exact
  counts.
- **Size:** 1,407 lines. Excluding the statement, doc comments, the atom pin and the axiom gate,
  about 1,100 are proof.
- **Reusable for the flagship as is:** all of `VlPreserve`; `Tr` and the per-instruction
  transformers; `segment_then_tail`, `tail_then_segment` and `tailPre_of_ground`. The SVE part of
  the flagship is essentially **done**, apart from items 2 and 3 in §2.

## 4. Revised flagship T1 estimate

**Estimate: about 5–8 agent-days.** Taking an agent-day as about 8 h of agent wall-clock, that is
40–65 agent-hours, with a central value of about 50 h. It means about 6–10 k proof lines and
about 1,000–2,000 Lean builds. **2–4 agent-days is not credible**, which agrees with Fable and
Astra. The basis follows.

| | vsum spike (measured) | SVE tail spike (measured) | flagship SVE128 kernel |
| --- | --- | --- | --- |
| Instructions | 56 | 7 (+ ISA-wide VL lemma) | **369** |
| Extension crossings | 1 site (`fadd .4s`, in a loop) | 1 block (`fadda`) | **72 vector FADD sites + 1 FADDA block** |
| Invariant | one 4-lane accumulator | none (≤2 iterations, unrolled) | **4-level cascade** (`Schedule.lean`: `numLevels = 4`, `levelPower` depends on `n`, promotion every block) over 8 × 4-lane accumulators (`Variant.neon = ⟨4, 8, 2⟩`), plus 2-way tail ILP, plus horizontal sums with the wheel's operand swaps (`foldSwapped`, `hsumSwapped`) |
| Branches | 2 | 2 | about 22 (`b.*` / `ret`), several nested loops |
| Cost | 1 h 40, ~145 builds, 961 lines | 1 h 00, ~65 builds, ~1,100 proof lines | — |

How the estimate is built:

1. **Linear scaling on instructions from vsum** (961 lines / 56 instructions ≈ 17 lines per
   instruction; 1 h 40 per 56 instructions): 369 instructions → ~6.3 k lines and ~11 h. This is
   the floor.
2. **Crossings.** In vsum one crossing costs a fetch lemma, a frame lemma, a register lemma and a
   segment restart (`loop_step`, about 25 lines plus `ofState_execFaddV4S_100`). The 72 FADD
   sites sit in unrolled bodies, so each is a separate segment boundary. Each boundary needs a
   ProofLib segment spec that names the full `regsOwn {rb0 with …}` shape with up to 8 live
   accumulator V registers and the loop counters.
   - With one generic, offset-parametric crossing lemma (written once), each site costs about
     15–30 lines plus a segment statement: **+2–3 k lines, +8–12 h**.
   - The segments are short, so symbolic-execution time per segment is small. But re-proof
     growth is real: in vsum, changing the segment shape forced re-running every segment
     (`Segments.lean` ~1–2 min per build). With about 75 segments, a shape change costs tens of
     minutes per iteration.
3. **Cascade invariant.** This is the dominant risk and has no analogue in either spike. The loop
   state has to be related to `Schedule.lean`'s `SumTree` model (`addRows`, level promotion,
   `levelPower size`) as an invariant over the outer loop. It also needs lemmas that the machine's
   per-lane accumulation is `eval` of the corresponding trees, with operand-order swaps that are
   **binary-specific** (`neonWheel`). Estimate: **+15–25 h**, 2–3 k lines.
   - The vsum `laneAcc` invariant took a small part of its 1 h 40.
   - This one is the nested, `n`-dependent case.
4. **SVE tail:** now about 1–3 h (items 2 and 3 of §2) instead of an unknown. The ISA-wide VL
   lemma and the block are done.
5. **Integration and contract.** This means the final binary contract v2 statement (ground
   resources, `VL128`, special values, FPSR) and the `subroutineOkExt` adequacy step, as in
   `vsum_T1`: **+4–8 h**.
6. **Build-throughput overhead.** Compare 145 builds per 1 h 40 (vsum) with 65 builds per 1 h 00
   (this spike). Expect about 15–25 builds per hour. At that rate, 1,000–2,000 builds is
   consistent with 50–80 h, unless segment builds get slow. Unrolled bodies with 8 live V
   registers in `sym_steps!` are untested at this size.

Sum: about 11 (floor) + 10 + 20 + 2 + 6 ≈ **50 h**.

- **Optimistic, ~40 h:** the crossing lemma is generic, and the cascade invariant maps cleanly
  onto `Schedule.lean`.
- **Pessimistic, ~65 h or more:** `sym_steps!` scales badly on the long NEON bodies, or the
  cascade proof needs restructuring `Schedule.lean`.

There are two places where the estimate could still be badly wrong, and both should be spiked
before committing:

- **(i)** One unrolled 8-accumulator body as a ProofLib segment between two FADD sites. This
  measures symbolic-execution time and RSS.
- **(ii)** The cascade invariant for one level-promotion step against `Schedule.addRows`.

## 5. Files

- `lean/FPLean/Spikes/SveTail/Spec.lean`: **statement, PROPOSED**. Defines `tailWords`, `pcAt`,
  `TailCode`, `addStep`, `tailFold`, `TailPre`, `TailPost` and `SveTailBlock`.
- `lean/FPLean/Spikes/SveTail/VlPreserve.lean`: (a).
- `lean/FPLean/Spikes/SveTail/Lanes.lean`: `ld1w` and lane lemmas.
- `lean/FPLean/Spikes/SveTail/Block.lean`: (b), `sveTailBlock`.
- `lean/FPLean/Spikes/SveTail/Atoms.lean`: the word pin (`#guard`).
- `lean/FPLean/Spikes/SveTail/Reentry.lean`: (c).
- `lean/FPLean/Spikes/SveTail/AxiomCheck.lean`: the axiom gate.

Import line for `lean/FPLean.lean`, not added by this spike:
`import FPLean.Spikes.SveTail.AxiomCheck`. It transitively imports every module above.
