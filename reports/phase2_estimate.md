# Phase 2 re-estimate after the two de-risking spikes (decision 8)

**Date:** 2026-12-22. **Brief:** `tasks/PHASE2_SPIKES.md` item 3. **Replaces:** the estimate in
`reports/phase1.md` §6 item 1 ("at least 5 agent-days; sum of terms 40–65 h; upper bound unknown").

All hours are agent wall-clock hours, the unit of `reports/phase1.md` §6. "Measured" means taken
from the two spikes below; "guessed" means a judgement with the reason given.

## 1. What the spikes proved and measured

Code: the pinned wheel's SVE128 `vectorized_inner_sum<float>`
(`kernels/torch_sum/wheel/vis_float_SVE128.raw.s`, 369 instructions, 72 vector `FADD .4S`).

| | Spike A: loop body | Spike B: cascade promotion |
|---|---|---|
| Files | `lean/FPLean/Spikes/Body/` | `lean/FPLean/Spikes/Cascade/` |
| Main results | `bodyIter` (one iteration, 17 instructions, 8 FADD), `bodyLoop` (any number of iterations), `loop_then_segment` and `rowData_of_ptsTo` (glue to ProofLib and to the input `ptsTo`) | `promoteStep` (the promotion block, 53 instructions on 3 paths, 24 FADD), `cascade_inv_step` (the outer-loop invariant step of `Schedule.blocks`), `foldRun` / `movRun` (generic) |
| Statement shape | one `StepReachesExt` fact over the full state: accumulators = `accV (addRows 32 acc r 1)`, `x0 += 0x80`, NZCV of `cmp`, `FPSR ||| rowFlags`, everything else unchanged | one `StepReachesExt` fact: levels 1–3 = `promote 32 lp i a`, level 0 unchanged, `FPSR ||| promFlags` (exactly the additions performed) |
| Wall clock, first green | 0.2 h (05:35 → 05:47) | 0.23 h (05:55 → 06:09) |
| Wall clock, total incl. glue, pins, axiom gate | 0.33 h | 0.27 h |
| Builds to first green / total | about 21 / 33 | about 19 / 23 |
| Per-module build (clean, incl. ~1.7 s lake and import overhead) | 1.7–2.5 s; `Block` 13.1 s | 1.8–4.8 s |
| Peak RSS | 4.23 GB (`Block`); 2.3–2.4 GB otherwise (import baseline 2.3 GB) | 2.42 GB |
| Lean lines | 1,079 (stepping rules 191, model 85, block 225, loop 111, glue 266, rest 201) | 1,055 (rules 134, model 152, runs 170, code facts 99, proof 300, rest 200) |
| Lines per instruction | block proof 13; with rules and model 29 | main proof 2.4 (125 lines / 53 instructions); with rules, runs and code facts 13 |
| Axioms | `propext`, `Classical.choice`, `Quot.sound` (gated in `AxiomCheck.lean`) | the same |

**The FADD question (brief item 1).** No vector `FADD` needed a crossing. ProofLib cannot run
`FADD .4S`, so a literal *ProofLib* segment containing one is impossible. Both spikes therefore ran
their blocks as full-state blocks over `StepExt` (the approved trusted extension), as the SVE-tail
spike did, and used ProofLib only at block boundaries. Spike A holds 8 FADDs with about 20 live
vector registers. Spike B holds 24 FADDs with **all 32** vector registers live. Neither needed a
split. Block size did hit a limit once: an unrolled 53-step proof with nested register-file terms
ran out of heartbeats (136 s, failed). Moving the steps into generic run lemmas fixed it
(continuation style over `StepReachesExt`; register file as a fold of updates). So the limit is
about how the proof is written, not about how big a block is.

**The cascade question (brief item 2).**
- *Invariant shape:* at every block boundary, levels 1–3 equal `blocks 32 lp a₀ 0 b` and level 0 is
  dead (`blocks_l0`). One outer iteration is `bodyLoop` (level 0 from zero over the block's rows),
  then `promoteStep` with `i = (b+1)·2^lp`. `cascade_inv_step` shows that the result is
  `blocks … (b+1)`, read from the end through `blocks_snoc`.
- *Per-level proofs:* none. One lemma covers every level's fold, on both sides: `fadd_fold` (model)
  and `foldRun` (code). Each use only supplies register maps and word maps, decided by `decide`.
- *Not covered yet:* the code-level composition of a whole outer iteration (`0x500 → 0x63c`). It
  needs the block entry's `stp q` spills to the stack frame and their reload, which the full-state
  invariant `Tr` does not cover yet (it fixes memory).

## 2. The §6.1 terms, replaced

Map of the 369 instructions: prologue with the `level_power`/mask setup, 84; block entry, 12;
**body, 17 (A)**; reload, 3; **promotion, 44 (B)**; block counter, 4; leftover setup, 18; leftover
loop, 17; reload and final combine, 31; 2-vector loop and combine, 16; SVE tail, 13; horizontal
reduce, `o ⊕ inner`, store and outer loop, 23; epilogue, 7; **zero-L1 path, 9 (B)**; side paths
(n < 96, small `lp`, no full block), 71. The spikes cover 70 instructions and 32 of the 72 FADDs.

| Term | §6.1 | Now | Basis |
|---|---|---|---|
| Stepping of regions whose rules already exist (leftover loop, final combine, 2-vector loop, zeroing moves in the prologue and side paths; about 125 instructions) | 11 h floor for all 369 (17 lines/instr) | 1–2 h | **measured:** 70 instructions in 0.6 h including design and model work (0.5–1 min per instruction), with a 2× margin |
| New instruction rules and their regions (scalar ALU incl. `clz`, `sbfx`, `csel`, `lslv`; `stp`/`ldp` of x, d, q with `sp`; `ldr`/`str s`; `mov s, v.s[i]`; scalar `fadd`; about 25 kinds, about 175 instructions) | (in the floor) | 3–6 h | **guessed:** Spike B's 5 new rules took under 0.1 h, but those were trivial; the memory-writing rules need a `Tr` with stack writes, which is new. ProofLib segments are an alternative for the scalar-only regions |
| FADD crossings | 8–12 h | **0 h** | **measured:** no crossing is needed; FADDs stay inside full-state blocks |
| Block ↔ ProofLib glue (about 6–10 boundaries) | (in integration) | 1–2 h | **partly measured:** Spike A's boundary (`loop_then_segment`, `rowData_of_ptsTo`) took about 0.1 h |
| Cascade invariant | 15–25 h | 3–8 h | **measured:** model step and promotion block, 0.27 h. **Guessed:** outer-block composition at code level with spills, 2–5 h; `level_power` and masks from the prologue (`clz`, `sbfx`, `lsl`) against `levelPower`, 1–3 h |
| Remaining loops (leftover, 2-vector, SVE `whilelo`) | (in the floor) | 0.5–1.5 h | **measured basis:** `bodyLoop` took about 0.1 h; same shape |
| SVE tail | 1–3 h | 1–3 h | **guessed, unchanged:** round 2's `sve_chain` covers the mechanism; placing it in the full proof is not measured |
| Integration | 4–8 h | **8–16 h** | **guessed, raised:** the spikes did not touch it, and it has the most distinct pieces: the `subroutineOkExt`/`visSpec` judgment (separation-logic pre and post, `stackFrame`, restoring d8–d15, x19–x21, x29/x30, `ret`); four entry regimes (n < 96, small `lp`, no full block, the remainders); the model equality `innerTree .neonWheel n` = the composition of the code's pieces (final combine, horizontal-reduce order, `o ⊕ inner`); the exact FPSR OR assembled over all blocks |
| **Sum** | **40–65 h** | **17.5–38.5 h** | |

**Build-count cross-check.** Measured: 0.4–2 builds per instruction (A 33/17, B 23/53). Module
builds take 2–13 s, with at most 4.2 GB peak RSS. The session ran about 60–80 builds per hour. For
369 instructions plus integration that is 150–750 builds, or 2–12 h. This is below the sum of the
terms, so builds are not the bottleneck: thinking is. The full `lake build` with the `ISAExtDecode`
audit (about 5 min, about 10 GB) is only needed per push. §6.1's 1,000–2,000 builds at 15–25 per
hour no longer apply.

**Calibration caveat.** The measured terms came in 30–50× under §6.1's guesses. One reason is that
the spikes took the two most regular regions. Another is that they built on Phase 1 infrastructure:
`Tr`, `reach_base`, the trusted extension and the SVE-tail glue. The terms that are still guessed
(integration above all) should not be discounted by that ratio. Keep §6.1's 2× uncertainty on them.

## 3. The total

| Line | Central | Range | Basis |
|---|---|---|---|
| **Binary T1 of the flagship** (`VisT1V2_SVE128`, 4 ≤ n, the v2.2 shape of decision 4) | **26 h** (about 3.5 agent-days) | **18–40 h** | §2 sum, rounded; integration dominates the spread |
| `row_sum` (n < 4), separate | 6 h | 4–10 h, or 0 h | **guessed.** By decision 9 it is outside the binary claim. It runs in a different function (the glue callback, `phase1.md` §6 item 4): a scalar loop on ProofLib at about vsum's rate, plus its statement for approval. 0 h if T-6f is trusted instead |
| First-return corollary (decision 3a(iii)), separate | 5 h | 3–8 h | **guessed.** A generic lemma that the per-block `StepReachesExt` facts keep the pc inside the executable image until the final `ret`. Combined with the LR-entry policy ("`x30₀` not executable at entry"), that gives the first return. Its statement needs owner approval |
| (not asked; for scale) DEFAULT binary T1 | 12 h | 8–15 h | **guessed:** same schedule, NEON-only code, with Spike A/B's lemmas reused for most of it |

The flagship SVE128 T1 with the two separate lines comes to about **37 h central, 25–58 h range**.

## 4. Next steps

**Biggest remaining unknown:** integration (8–16 h, all guessed). Inside it, the riskiest pieces are:
- the stack: spills inside full-state blocks, and how they line up with `visSpec`'s `stackFrame` and
  the callee-saved registers;
- the top-level judgment glue.

**Cheapest next step that shrinks it:** an *integration-skeleton* spike, time box 4 h. Prove the
judgment of `VisT1V2_SVE128` from per-region facts that are taken as explicit hypotheses, one
`StepReachesExt`-shaped hypothesis per region of the map in §2. Nothing is assumed silently: the
theorem states its hypotheses. This settles the judgment glue, the regime split and the
model-equality shape. It turns the largest guessed term into a list of region lemmas, each sized
like the two spikes. One region lemma that needs a new kind of state change is the stack-writing
`Tr`. A good first instance is the outer block iteration `0x500 → 0x63c`, because it also closes
the cascade composition.

## 5. Route check

**Segment-and-glue (decision 7) still looks right. Route (b) does not need costing.** Route (b),
the patched vendor decoder, was meant to remove the 72 FADD crossings. The spikes show that route (a)
has none. FADDs run inside full-state blocks over `StepExt` through the approved trusted extension,
without a vendor fork, and ProofLib only joins at block boundaries, at about 0.1 h per boundary.
Route (b) would add a trusted vendor patch and save nothing measured.

**What changes within route (a):** most of the work is now full-state `StepExt` blocks with generic
run lemmas, not ProofLib segments. Where ProofLib's automation is cheaper (the scalar-only prologue
and the side paths), use ProofLib segments. Decide that region by region.

## 6. For the owner

- **Spike A's wording.** The brief asked for "a single ProofLib segment". That is impossible on
  route (a), because ProofLib cannot execute `FADD .4S`. The spike proved the body as a single
  full-state `StepExt` block instead, glued to ProofLib on both sides (`loop_then_segment`). That
  answers the brief's question (no crossings, no split), but not in its literal form.
- **No approved statement was touched,** and no spike needed one changed (S5 not triggered). All
  spike files are EVIDENCE.
- **Decisions open:**
  - whether to fund Phase 2 at about 26 h (18–40 h) for the flagship T1, plus the two separate lines;
  - whether to run the 4 h integration-skeleton spike first;
  - whether `row_sum` is verified (4–10 h) or T-6f is trusted;
  - approving the statement shape of the first-return corollary when it is proposed.
