# Phase 2 re-estimate after the two de-risking spikes (decision 8)

**Date:** 2026-12-22. **Brief:** `tasks/PHASE2_SPIKES.md` item 3. **Replaces:** the estimate in
`reports/phase1.md` §6 item 1 ("at least 5 agent-days; sum of terms 40–65 h; upper bound unknown").
**Revised** the same day after the two independent reviews (`reports/reviews/2026-12-22-astra-spikes.md`,
`reports/reviews/2026-12-22-fable-spikes.md`; brief `tasks/PHASE2_SPIKES_FIX.md`). §7 lists what changed.

All hours are agent wall-clock hours, the unit of `reports/phase1.md` §6. "Measured" means taken
from the two spikes below; "guessed" means a judgement with the reason given.

## 1. What the spikes proved and measured

Code: the pinned wheel's SVE128 `vectorized_inner_sum<float>`
(`kernels/torch_sum/wheel/vis_float_SVE128.raw.s`, 369 instructions, 72 vector `FADD .4S`).

| | Spike A: loop body | Spike B: cascade promotion |
|---|---|---|
| Files | `lean/FPLean/Spikes/Body/` | `lean/FPLean/Spikes/Cascade/` |
| Main results | `bodyIter` (one iteration, 17 instructions, 8 FADD), `bodyLoop` (any number of iterations), `loop_then_segment` (exit-side glue: from the loop's exit into a following ProofLib segment) and `rowData_of_ptsTo` (the input `ptsTo` gives the row reads); no entry-side composition from a preceding segment's exit invariant | `promoteStep` (the promotion block, 53 instructions on 3 paths, 24 FADD), `cascade_inv_step` (the outer-loop invariant step of `Schedule.blocks`), `foldRun` / `movRun` (generic) |
| Statement shape | one `StepReachesExt` fact over the full state: accumulators = `accV (addRows 32 acc r 1)`, `x0 += 0x80`, NZCV of `cmp`, `FPSR ||| rowFlags`; the rest of the state unchanged except the scratch registers V10, V11, V21, V22. Of the SVE state only `VL` is framed (not P0–P15, FFR or the Z bits above 128), which matters when composing with the SVE tail | one `StepReachesExt` fact: levels 1–3 = `promote 32 lp i a`, level 0 unchanged, `FPSR ||| promFlags` (exactly the additions performed) |
| Wall clock, first green | 0.2 h (05:35 → 05:47) | 0.23 h (05:55 → 06:09) |
| Wall clock, total incl. glue, pins, axiom gate (to the commit timestamp) | 0.32 h (05:35 → 05:54) | 0.27 h (05:55 → 06:11) |
| Builds to first green / total | about 21 / 33 | about 19 / 23 |
| Per-module build (clean, incl. ~1.7 s lake and import overhead) | 1.7–2.5 s; `Block` 13.1 s | 1.8–4.8 s |
| Peak RSS | 4.23 GB (`Block`); 2.3–2.4 GB otherwise (import baseline 2.3 GB) | 2.42 GB |
| Lean lines | 1,079 (stepping rules 191, model 85, block 225, loop 111, glue 266, rest 201) | 1,055 (rules 134, model 152, runs 170, code facts 99, proof 300, rest 200) |
| Lines per instruction | block proof 13; with rules and model 29 | main proof 2.4 (125 lines / 53 instructions); with rules, runs and code facts 13 |
| Axioms | `propext`, `Classical.choice`, `Quot.sound` (gated in `AxiomCheck.lean`) | the same |

**The FADD question (brief item 1).** No vector `FADD` needed a crossing. ProofLib cannot run
`FADD .4S`, so a literal *ProofLib* segment containing one is impossible. Both spikes therefore ran
their blocks as full-state blocks over `StepExt` (the approved trusted extension), as the SVE-tail
spike did. ProofLib is meant to join only at block boundaries; of those joins, only the exit side of
Spike A's loop is proved (`loop_then_segment`). Spike A holds 8 FADDs with about 20 live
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
  invariant `Tr` does not cover yet (it fixes memory). This is a correctness dependency, not only a
  cost: the body clobbers V10, V11, V21 and V22, which hold L3[1], L2[3], L2[2] and L2[6]. The
  cascade is correct at code level only together with the unproved spills at `0x508`/`0x50c` and
  the reloads at `0x574`/`0x57c`.

## 2. The §6.1 terms, replaced

Map of the 369 instructions: prologue with the `level_power`/mask setup, 84; block entry, 12;
**body, 17 (A)**; reload, 3; **promotion, 44 (B)**; block counter, 4; leftover setup, 18; leftover
loop, 17; reload and final combine, 31; 2-vector loop and combine, 16; SVE tail, 13; horizontal
reduce, `o ⊕ inner`, store and outer loop, 23; epilogue, 7; **zero-L1 path, 9 (B)**; side paths
(n < 96, small `lp`, no full block), 71. The spikes cover 70 instructions and 32 of the 72 FADDs.

| Term | §6.1 | Now | Basis |
|---|---|---|---|
| Stepping of regions whose rules and lemmas already exist (zeroing moves in the prologue and side paths via `movRun`; the 2-vector loop and combine; about 80 instructions) | 11 h floor for all 369 (17 lines/instr) | 0.7–1.5 h | **measured rate:** 70 instructions in 0.6 h including design and model work (0.5–1 min per instruction) |
| Leftover loop and final combine (`0x640`–`0x744`, about 48 instructions) | (in the floor) | 1–3 h | **not reuse.** The leftover loop at `0x688`–`0x6c8` has another chunk-to-accumulator permutation, other scratch registers (v11, v21, v28, v22) and the bound in `x8`. The v10/v28 swap at `0x640`–`0x64c` means `l3Reg` no longer holds. The final combine (`0x6d8`–`0x738`) writes to destinations other than its sources. `accReg`, `bodyWrites`, `iCmp` and `bodyWords` are hard-wired in `Body/`, so they must be parametrised or the region re-proved. **Stepping at the measured rate** (0.4–0.8 h); **parametrisation guessed** |
| New instruction rules and their regions (scalar ALU incl. `clz`, `sbfx`, `csel`, `lslv`; `stp`/`ldp` of x, d, q with `sp`; `ldr`/`str s`; `mov s, v.s[i]`; scalar `fadd`; about 25 kinds, about 175 instructions) | (in the floor) | 3–6 h | **guessed:** Spike B's 5 new rules took under 0.1 h, but those were trivial; the memory-writing rules need a `Tr` with stack writes, which is new. ProofLib segments are an alternative for the scalar-only regions |
| FADD crossings | 8–12 h | **0 h** | **measured:** no crossing is needed; FADDs stay inside full-state blocks. An architectural saving, separate from the stepping rate |
| Block ↔ ProofLib glue (about 6–10 boundaries, both directions) | (in integration) | 2–4 h | **partly measured:** 0.1 h for one boundary, in the exit direction only, for a block that writes no memory (`loop_then_segment`, `rowData_of_ptsTo`). **Guessed:** the entry direction (no `segment_then_loop` exists: a preceding segment's exit invariant must establish the block's precondition) and boundaries around memory-writing blocks |
| Cascade invariant | 15–25 h | 3–8 h | **measured:** model step and promotion block, 0.27 h. **Guessed:** outer-block composition at code level with the `stp q`/`ldp q` spills it depends on (§1), 2–5 h; `level_power` and the masks from the prologue (`clz`, `sbfx`, `lsl`) against `levelPower`, including `PromPre`'s `x20`, `x11` and `i < 2^64`, 1–3 h |
| Loop invariants (leftover, 2-vector, SVE `whilelo`) | (in the floor) | 0.5–1.5 h | **measured basis:** `bodyLoop` took about 0.1 h; the leftover loop needs the parametrised body above |
| SVE tail | 1–3 h | 1–3 h | **guessed, unchanged:** round 2's `sve_chain` covers the mechanism; placing it in the full proof is not measured. The body frames only `VL` of the SVE state, so the composition must re-establish P0/FFR facts for the tail |
| Integration | 4–8 h | **8–16 h** | **guessed, raised:** the spikes did not touch it, and it has the most distinct pieces: the `subroutineOkExt`/`visSpec` judgment (separation-logic pre and post, `stackFrame`, restoring d8–d15, x19–x21, x29/x30, `ret`); four entry regimes (n < 96, small `lp`, no full block, the remainders); the model equality `innerTree .neonWheel n` = the composition of the code's pieces (final combine, horizontal-reduce order, `o ⊕ inner`); the exact FPSR OR assembled over all blocks |
| **Proof work, sum** | **40–65 h** | **19–43 h** | |
| Review and fix rounds | — | 3–8 h | **guessed:** Phase 1 needed five rounds. Proofs are machine-checked, so rounds should be shorter: about 3 rounds of 1–2.5 h |
| Proposing the new statements and getting them approved (agent side; the owner's time is not counted) | — | 1–3 h | **guessed:** the region lemmas stay EVIDENCE; the T1 statement and any new trusted rows need a proposal, gates and the approved-statements comparator |
| CI turnaround | — | 1–2 h | **guessed:** a full CI run on `vm/work` takes about 1 h. Work continues while it runs, so only the waits at checkpoints (one per review round) are counted |
| **Total, flagship T1** | **40–65 h** | **24–56 h** | |

**How much is measured.** In the original sum (17.5–38.5 h) the guessed terms were about 15 of
17.5 h at the low end and 33 of 38.5 h at the high end. In the corrected total (24–56 h) they are
about 22 of 24 h and 52 of 56 h: only the stepping rate, the loop-invariant basis and the
0.37 h actually spent on the cascade and glue pieces are measured.

**Build-count cross-check.** Measured: 0.4–2 builds per instruction (A 33/17, B 23/53). Module
builds take 2–13 s, with at most 4.2 GB peak RSS. The spikes ran 56 builds in 0.6 h, about 90 per
hour. For 369 instructions plus integration that is 150–750 builds, or 2–8 h. This is below the sum of the
terms, so builds are not the bottleneck: thinking is. The full `lake build` with the `ISAExtDecode`
audit (about 5 min, about 10 GB) is only needed per push. §6.1's 1,000–2,000 builds at 15–25 per
hour no longer apply.

**Calibration.** The like-for-like comparison is stepping. At the measured rate, all 369
instructions would take about 0.6 h × 369/70 ≈ 3.2 h, against §6.1's 11 h floor: about 3.5× lower.
Removing the FADD crossings (8–12 h) is a separate saving that comes from the architecture (full-state
blocks), not from a faster rate. The spikes took the two most regular regions and built on Phase 1
infrastructure (`Tr`, `reach_base`, the trusted extension, the SVE-tail glue), so even the 3.5× need
not carry over. The guessed terms keep §6.1's 2× uncertainty.

## 3. The total

| Line | Central | Range | Basis |
|---|---|---|---|
| **Binary T1 of the flagship** (`VisT1V2_SVE128`, 4 ≤ n, the v2.2 shape of decision 4), proof work | **30 h** | 19–43 h | §2 proof-work sum. The upper end is **unverified until the integration-skeleton spike** has run; it is not a bound |
| Same, with review rounds, statement approval and CI turnaround | **39 h** (about 5 agent-days) | 24–56 h | §2 total; upper end unverified, as above |
| `row_sum` (n < 4), separate | 12 h | 8–16 h, or 0 h | **guessed.** By decision 9 it is outside the binary claim. The contiguous 1–3-element path first calls `multi_row_sum<float,4>` with zero rows (`bl 0x33d4e10` at `0x33f730c`, in `cascade_sum_float_loop_SVE128.raw.s`), and only then runs the scalar loop. That callee is not in the pinned listings (`kernels/torch_sum/wheel/bytes.sha256`). Verifying the path needs the callee's bytes pinned, its zero-row behaviour proved, the call composed (`bl`, frame, return) and the scalar loop proved, plus a statement for approval. **0 h** if the owner trusts the path instead (T-6f). Zero-length input is a separate row (T-6b) |
| First-return corollary (decision 3a(iii)), separate | 8 h | 6–12 h | **guessed.** `StepReachesExt` does not constrain intermediate pcs, so the block facts alone do not give it. The approved approach (`TRUSTED.md`, "Phase 2 first-return target"): port the vendor lemmas `subroutine_ok_stepsUntil_of_sentinel_lr_proof` and `steps_to_stepsUntil_subroutineStop` to `StepExt` (permission preservation from no `svc` / `msr tpidr`), under explicit hypotheses: `x30₀` not executable at entry, executable-image coverage, image well-formedness, `ElfCodeLoaded img s0.mem`, `RxNoSvc` and `RxNoMsrTpidr`. Its statement needs owner approval. **Residuals that stay:** execution confinement (3b) and proof that an actual `ret` ran (3c) |
| (not asked; for scale) DEFAULT binary T1 | 12 h | 8–15 h | **guessed:** same schedule, NEON-only code, with Spike A/B's lemmas reused for most of it |

The flagship SVE128 T1 with the two separate lines comes to about **59 h central, 38–84 h range**
(30 + 9 overheads + 12 + 8; 0 h for `row_sum` if T-6f is trusted, giving 47 h central). The upper
ends are unverified.

## 4. Next steps

**Biggest remaining unknown:** integration (8–16 h, all guessed). Inside it, the riskiest pieces are:
- the stack. Spills inside full-state blocks are not a side issue: the body clobbers V10, V11, V21
  and V22 (L3[1], L2[3], L2[2], L2[6]), so the cascade is correct at code level only with the
  unproved `stp q` spills at `0x508`/`0x50c` and the reloads at `0x574`/`0x57c`. They must also line
  up with `visSpec`'s `stackFrame` and the callee-saved registers;
- the top-level judgment glue, including the entry-side ProofLib → block direction, which no spike
  has proved.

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
without a vendor fork, and ProofLib only joins at block boundaries. One such join is proved (exit
side, memory-preserving block, about 0.1 h); the entry side and memory-writing blocks are costed as
guesses in §2. Route (b) would add a trusted vendor patch and save nothing measured.

**What changes within route (a):** most of the work is now full-state `StepExt` blocks with generic
run lemmas, not ProofLib segments. Where ProofLib's automation is cheaper (the scalar-only prologue
and the side paths), use ProofLib segments. Decide that region by region.

## 6. For the owner

- **Spike A's wording.** The brief asked for "a single ProofLib segment". That is impossible on
  route (a), because ProofLib cannot execute `FADD .4S`. The spike proved the body as a single
  full-state `StepExt` block instead, with exit-side glue to a following ProofLib segment
  (`loop_then_segment`) and the input link (`rowData_of_ptsTo`); the entry side is not proved. That
  answers the brief's question (no crossings, no split), but not in its literal form.
- **No approved statement was touched,** and no spike needed one changed (S5 not triggered). All
  spike files are EVIDENCE.
- **Decisions open:**
  - whether to run the 4 h integration-skeleton spike first (recommended by both reviews), before
    committing to the flagship T1 at about 39 h (24–56 h, upper end unverified) including overheads;
  - whether `row_sum` is verified (8–16 h, including the unpinned callee `multi_row_sum<float,4>`)
    or T-6f is trusted;
  - approving the statement shape of the first-return corollary (6–12 h) when it is proposed.

## 7. Changes after the independent reviews

- **Range wording.** The upper ends are now marked unverified until the integration-skeleton spike;
  §2 states how much of each end is guessed.
- **Calibration.** The unsupported "30–50×" is gone. The like-for-like stepping comparison is about
  3.5× (3.2 h vs 11 h). Removing the crossings is listed as a separate, architectural saving.
- **Glue.** It is qualified as exit-side only, measured for a block that writes no memory. The term
  rose from 1–2 h to 2–4 h. The stack dependency of the cascade is named in §1 and §4.
- **Leftover loop and final combine.** These are no longer treated as reuse: 1–3 h for the region,
  with stepping at the measured rate and parametrisation guessed.
- **Frame.** The Spike A statement-shape row names the scratch registers and the SVE fields that are
  not framed.
- **New lines.** Review rounds (3–8 h), statement approval (1–3 h) and CI turnaround (1–2 h).
- **Separate lines re-guessed.** `row_sum` rose from 4–10 h to 8–16 h (the callee). The first-return
  corollary rose from 3–8 h to 6–12 h and is rebased on the vendor-lemma port, with the 3b and 3c
  residuals kept.
- **Net effect on the totals.**
  - Flagship T1 proof work: 26 h (18–40 h) became 30 h (19–43 h).
  - With overheads: 39 h (24–56 h).
  - With the separate lines: 37 h (25–58 h) became 59 h (38–84 h).
- **Not done:** the optional `BodyPre`/`PromPre` non-vacuity witnesses. A concrete state needs code,
  permissions and readable data in the vendor `Mem`, which does not close by `decide` in the
  15 minutes allowed. The Astra review checked satisfiability by hand (its note 5).
