# Phase 2 re-estimate after the two de-risking spikes (decision 8)

**Date:** 2026-12-22. **Brief:** `tasks/PHASE2_SPIKES.md` item 3. **Replaces:** the estimate in
`reports/phase1.md` §6 item 1 ("at least 5 agent-days; sum of terms 40–65 h; upper bound unknown").
**Revised** the same day after the two independent reviews (`reports/reviews/2026-12-22-astra-spikes.md`,
`reports/reviews/2026-12-22-fable-spikes.md`; brief `tasks/PHASE2_SPIKES_FIX.md`). §7 lists what changed.
**Updated** after the integration-skeleton spike (`tasks/PHASE2_INTEGRATION_SPIKE.md`): §8 has its
measured numbers, the open region facts with sizes, and the recomputed totals, which replace §3.
**Revised** after the two independent reviews of that spike (`reports/reviews/2026-12-22-astra-integration.md`,
`reports/reviews/2026-12-22-fable-integration.md`; brief `tasks/PHASE2_INTEGRATION_FIX.md`): §8.5
lists the fixes; §8.1, §8.3 and §8.4 are updated. The flagship statement `VisT1V2_SVE128` is
**PROPOSED, not approved** (Checkpoint 1, decision 2).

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
| SVE tail | 1–3 h | 1–3 h | **guessed, unchanged:** round 2's `sve_chain` covers the mechanism; placing it in the full proof is not measured. (`TailPre` needs no incoming P0 or FFR facts: `whilelo` sets P0) |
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

## 3. The total (before the integration spike; superseded by §8.4)

| Line | Central | Range | Basis |
|---|---|---|---|
| **Binary T1 of the flagship** (`VisT1V2_SVE128`, PROPOSED, 4 ≤ n, the v2.2 shape of decision 4), proof work | **30 h** | 19–43 h | §2 proof-work sum. The upper end is **unverified until the integration-skeleton spike** has run; it is not a bound |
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
judgment of `VisT1V2_SVE128` (a PROPOSED statement) from per-region facts that are taken as explicit hypotheses, one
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

## 8. Integration-skeleton spike (measured)

Brief: `tasks/PHASE2_INTEGRATION_SPIKE.md` (owner-funded, 4 h box from 09:58 UTC). Files:
`lean/FPLean/Spikes/Integration/`, all EVIDENCE. The headline's conclusion `VisT1V2_SVE128`
(`Kernels/TorchSum/T1V2.lean`) is a **PROPOSED** statement; it was not changed. No approved
statement was touched or needed changing (S5 not triggered). Axioms of every headline: `propext`, `Classical.choice`, `Quot.sound`
(gated in `AxiomCheck.lean`).

### 8.1 What closed

- **Headline:** `skeleton : RegionFacts code → VisT1V2_SVE128 code` (`Judgment.lean`), proved,
  with the PROPOSED `VisT1V2_SVE128` as conclusion. No `ModelFacts` is left: both model equalities
  are proved.
- **The five parts of brief item 1, all closed:**
  - *judgment glue, both directions* — the entry side (the precondition's `∗` and the heap give
    readable code and data, a read-write output word and 176-byte frame, disjointness, `VL = 128`)
    and the exit side (final heap = entry heap with the output word and frame bytes replaced; the
    caller's `R` kept);
  - *stack frame and callee-saved registers* — `sp`, `x19..x29`, `d8..d15` from the exit cut and
    `Keep`;
  - *entry regimes* — `n < 96`, small `lp`, no full block, no leftover row, no vector-tail step, no
    scalar tail, all composed in `Compose.core`;
  - *model equality* — `rmain_eq` (the regions' result chain is `accSum .neonWheel o n x`,
    `ModelValue.lean`) and `gmain_eq` (their flag chain is `accFlags .neonWheel o n x`,
    `ModelFlags.lean`: every addition the regions perform is a node of `innerTree .neonWheel n`, and
    every node is one of them);
  - *FPSR OR across blocks* — `blkF` folded over the outer loop (`allF_blocks`).
- **Item 2 (shape check):** the `body` and `prom` fields are discharged from `Body.bodyLoop` and
  `Cascade.promoteStep` with no field changed (`Shape.body_field`, `Shape.prom_field`). Adapters:
  `CodeHasWords` (code bytes at an offset), `rowData_of_bytes`, the `lp ≤ 14` and `m < 2^56` bounds,
  and transport of the frame slots and block-control registers across the spikes' frames.
- **Item 3 (stretch), closed:** the stack-writing `Tr` (`OuterKit.lean`: `stp q` to the frame as a
  `FrameOnly` memory change, read-back of the spilled bytes, `ldp q` reload) and the outer block
  iteration `0x150 → 0x28c` (absolute `0x33dc500 → 0x33dc63c`): `entry_field` (spills at
  `0x508`/`0x50c`), `reload_field` (`0x574`/`0x57c`), `count_field`, composed as `outer_iter`.
  After the review fixes (§8.5), `skeleton_open : RegionFactsOpen code → CodeWords code →
  VisT1V2_SVE128 code` (`Open.lean`) states the headline with only the **18** open fields and the
  code words as hypotheses (`sideNoTail`, `epi` and `comb1` are now proved, `Small.lean`).

### 8.2 Measured numbers

| | Integration spike |
|---|---|
| Wall clock, proofs (first commit-ready skeleton + shape + stretch; then flags) | 0.78 h (09:58 → 10:45), + 0.13 h flags (10:45 → 10:53) = **0.92 h** |
| Builds (`lake build` invocations, failures included) | about 83 to 10:53 |
| Per-module build | 1–5 s each; clean rebuild of the 12 modules 17 s |
| Peak RSS | 4.74 GB (module chain); axiom audit 4.75 GB |
| Lean lines (original spike, before the §8.5 fixes; now 3,449 in 13 files) | 3,054 in 12 files: region statements 528, composition 311, heap glue 240, judgment 239, model 406, shape 236, store kit and outer iteration 864, open headline 133, pins and gate 97 |
| Instructions proved at code level (original spike; 100 of 369 after §8.5) | 19 new (block entry 12, reload 3, counter 4) + the spikes' 70 = 89 of 369 |

**Rates.** The outer iteration with the new store kit: 19 instructions in about 0.37 h, about
1.2 min per instruction including new rules (the spikes: 0.5–1 min without new state changes).
Builds: about 90 per hour, as in the spikes.

### 8.3 Open region facts, sized

Every remaining hypothesis is one field of `RegionFactsOpen` (one contiguous range, pre and post at
its entry and exit only), plus `CodeWords` (the code bytes at **nine** offsets: the six of
`OuterWords` — block entry, body, reload, promotion, zero-L1 path, counter — and the words of
`sideNoTail`, `epi` and `comb1`; the first version of this section said three, wrongly). Sizes use
the measured rates (0.5–1.2 min per instruction) plus the named extra work; extra work is
**guessed**. Updated after the review fixes: 18 fields, 269 instructions.

| Field | Range | Instr. | Extra work beyond stepping | Size |
|---|---|---|---|---|
| `pro1` | `0x000–0x0ac` | 44 | `stp x/d` with `sp` (the store kit generalises), `clz`, `sbfx`, `csel`, first entry tests | 0.5–1.2 h |
| `pro2` | `0x0b0–0x0c4` | 6 | `lslv`, large-`lp` path | 0.1–0.3 h |
| `pro3` | `0x0c8–0x14c` | 34 | masks against `levelPower` (`x20`, `x11`), zeroing L1–L3 (`movRun`) | 0.5–1.5 h |
| `left1` | `0x290–0x29c` | 4 | L3 swap, `x21` reload | 0.05–0.15 h |
| `left2` | `0x2a0–0x2a4` | 2 | | 0.05–0.1 h |
| `left3` | `0x2a8–0x2d4` | 12 | spills (store kit), zero L0 | 0.15–0.4 h |
| `leftLoop` | `0x2d8–0x318` | 17 | Spike A's loop with other registers and bound: parametrise `Body/` or re-prove | 0.5–2 h |
| `comb2` | `0x324–0x394` | 29 | final combine, destinations other than sources (`combine`) | 0.4–1 h |
| `vtLoop` | `0x398–0x3ac` | 6 | loop invariant over `vecTail` | 0.2–0.5 h |
| `vtIdx` | `0x3b0` | 1 | | 0.02–0.05 h |
| `fold` | `0x3b4–0x3d4` | 9 | `foldAcc` (three `foldStep`s) | 0.15–0.4 h |
| `sveTail` | `0x3d8–0x408` | 13 | re-enter `Spikes/SveTail` at this entry (`TailPre` needs no incoming P0/FFR: `whilelo` sets P0) | 0.5–2 h |
| `store` | `0x40c–0x464` | 23 | `mov s, v.s[i]`, scalar `fadd` (`hsum`, `o ⊕ inner`), 32-bit store to `*out` | 0.4–1.2 h |
| `sideSmallN` | `0x4a8–0x50c` | 26 | `n < 96` set-up | 0.3–0.8 h |
| `sideLp` | `0x510–0x520` | 5 | | 0.1–0.2 h |
| `sideNoVt` | `0x52c–0x530` | 2 | | 0.03–0.1 h |
| `sideNoLeft` | `0x534–0x554` | 9 | | 0.1–0.3 h |
| `sideNoBlk` | `0x558–0x5c0` | 27 | | 0.3–0.8 h |
| `CodeWords` (nine offsets) | — | — | `CodeHasWords` on the pinned bytes by `decide`/`rfl` (no `native_decide`), or a hypothesis that `code` is the pinned image | 0.1–0.5 h |
| Restating to the fixed interface | — | — | the alias side conditions (`Disj`) in the fields that touch memory (`pro1`, `left1`, `left3`, `leftLoop`, `vtLoop`, `sveTail`, `store`, `sideNoBlk`), `*out` carried only into `store`, SP write-back in `pro1` | 0.5–1.5 h |
| **Sum of rows** | | **269** | | **5.0–15 h** |
| **Range used** | | | pure stepping floor 269 × 0.5–1.2 min = **2.2–5.4 h**, plus the extra work and restating above; low end raised to 6 h as both reviews suggest (the rows' low ends assume every extra item goes as fast as the fastest so far) | **6–15 h**, central 10 h |

No `ModelFacts` item is open.

### 8.4 Recomputed totals

| Line | Central | Range | Measured / guessed |
|---|---|---|---|
| Integration (judgment, frame, regimes, model, FPSR) | done | 0.95 h to the spike commit (0.92 h of proof work, §8.2), plus the review fixes (§8.5) | **measured** |
| Remaining proof work: the 18 open fields, restating and the code words (§8.3) | 10 h | 6–15 h | stepping floor **measured** (2.2–5.4 h); extra work per field and restating **guessed** |
| Review rounds | 4 h | 3–8 h | **guessed** (unchanged) |
| Statement proposal and approval (agent side) | 2 h | 1–3 h | **guessed** (unchanged) |
| CI turnaround | 1.5 h | 1–2 h | **guessed** (unchanged) |
| **Flagship T1, remaining** | **18 h** (about 2–3 agent-days) | **11–28 h** | upper end **no longer** carries the unverified integration term. Approval of the PROPOSED `VisT1V2_SVE128` itself is an owner decision and is not agent time |
| `row_sum` (n < 4), separate | 12 h | 8–16 h, or 0 h | **guessed** (unchanged, §3) |
| First-return corollary, separate | 8 h | 6–12 h | **guessed** (unchanged, §3) |
| **With the separate lines** | **38 h** | **25–56 h** | 26 h central (17–40 h) if T-6f is trusted |

The previous total (§3) was 39 h (24–56 h) for the flagship with overheads, with an unverified
upper end. The first version of this section said 16 h (10–27 h); after the review fixes it is
18 h (11–28 h) remaining, plus the integration work already spent. What is measured: the
integration term (closed), the stepping rate (now including a memory-writing block), the build rate
and the memory peak. What is still guessed: the extra work named per field in §8.3 (largest:
`leftLoop` parametrisation, `sveTail` re-entry, `pro3` against `levelPower`), and all overheads.

### 8.5 Fixes after the independent reviews

Both reviews (`reports/reviews/2026-12-22-astra-integration.md`,
`reports/reviews/2026-12-22-fable-integration.md`) said NOT READY: as committed at 3291a69,
`RegionFactsOpen code` had false fields, so `skeleton_open` was vacuous for the real binary. Fixed
under `tasks/PHASE2_INTEGRATION_FIX.md` (2 h box from 11:47 UTC):

- **Output word (blocker).** `CutStore` no longer carries `OutIs E s.mem E.o`, so `sveTail` and
  `sideNoTail` no longer promise a memory fact their entry does not give. The entry fact `hout0`
  (`Judgment.lean`) is now passed to `core` and carried through every region before the store by
  `Keep` (`Compose.MemO`, `seqO`, via `outIs_keep`). `store` takes `OutIs E s.mem E.o` as part of
  its entry predicate.
- **Aliasing (blocker).** `Region` now has the entry disjointness `Disj code E` as a hypothesis
  (moved from `Compose.lean` to `Regions.lean`). This makes `pro1` (the pointer array apart from the
  `stp` at `0x020` before the `ldp` at `0x038`) and `store` (the output word apart from the saved
  registers, `str` at `0x458`) true. The proved fields needed only an extra unused argument.
- **Audit (item 3).** Every open field is checked for the two classes (post facts implied by entry,
  `Keep` and the instructions; memory accesses safe under `MemOK` and `Disj`), one line each in
  the module doc of `Regions.lean`. No further false field was found. One subtle case:
  `vtIdx`'s `x0 = x12 = iv` also holds when `nT = 0`, by the 64-bit wrap of `x5₀ = q − 2 − 8m`.
  The `prom` field's two ranges (a real branch path) are now documented as the one exception to
  "one contiguous range".
- **Non-vacuity (item 4), machine-checked.** `sideNoTail` (2 instructions), `epi` (7: `ldp` of
  `x19/x20`, four `ldp d`, the post-index `ldp x29, x30, [sp], #0xb0`, `ret`) and `comb1` (2) are
  proved as region lemmas against the restated interface (`Small.lean`) and plugged into
  `regionFacts_of`: 8 of 26 fields (100 of 369 instructions) are now proved. Their words are pinned
  to the listing (`Atoms.lean`), and their axioms are gated.
- **Operand order (item 5): matches, no S5 stop.** Checked against
  `kernels/torch_sum/wheel/vis_float_SVE128.raw.s`:
  - `combine` (`comb2`, `0x6d8–0x738`): all 24 `fadd`s have the accumulator chain as first operand,
    as `addVec acc level`;
  - `vecTail` (`vtLoop`, `0x750`/`0x754`): `fadd v0, v0, v9` and `fadd v3, v3, v4`, accumulator first,
    as `addVec (ps.take 8) leaves`;
  - `hsum` (`store`, `0x7c4–0x800`): columns 0 and 4 as `fa ⊕ p` (`fadd s2, s2, s0`;
    `fadd s0, s0, s1`), columns 1, 2, 3, 5, 6, 7 as `p ⊕ fa`, which is `hsumSwapped = [1, 2, 3, 5, 6, 7]`;
    then `fadd s0, s3, s0` is `o ⊕ inner`, as `accSum`;
  - also `foldAcc` (`0x764–0x77c`; only `ps[1] += ps[3]` swapped, `foldSwapped = [(2, 1)]`) and the
    SVE tail (`fadda`, in order from `+0`, as `addSeq .zero`).
- **Text.** `OuterWords` has six offsets (now nine in `CodeWords`); every mention of
  `VisT1V2_SVE128` says PROPOSED; the open fields are re-costed from the stepping floor (§8.3), and
  the totals are recomputed (§8.4); the LOG timing is corrected.

## 9. Phase 2 actuals (2026-12-22, `tasks/PHASE2_FLAGSHIP.md`)

**Result.** All 18 open fields are proved **as stated in `Open.lean`; none was restated and none was found
false.** `CodeWords pinnedCode` is proved in the kernel. `visT1V2_SVE128_pinned : VisT1V2_SVE128 pinnedCode`
and `visContractV2_2_SVE128_pinned` have no hypotheses (`Proofs/SVE128/Final.lean`). Both are proved, but only the
first statement is approved (Checkpoint 2): the **statement** of the binary contract v2.2 is still **PROPOSED**.
Two independent reviews confirmed the proof with caveats and no blocker (`reports/reviews/2026-12-22-astra-phase2.md`,
`reports/reviews/2026-12-22-fable-phase2.md`); their fixes are in `tasks/PHASE2_FIXES.md`.

Times are wall-clock. Stream times are **harness-reported** run durations and cannot be audited from the
repository. Most streams wrote and checked their fields together, so an actual
time per field does not exist for them; the stream's total is given instead, which bounds each field.

| Stream | Fields (estimate, §8.3) | Sum of estimates | Actual, whole stream | Per field, where measured |
|---|---|---|---|---|
| Kit (lead) | `vtIdx` (0.02–0.05 h) and the shared rules | not a row in §8.3 | 16:06 → 16:32, 0.43 h with item 1 | not separated |
| A | `pro1` 0.5–1.2, `pro2` 0.1–0.3, `sideLp` 0.1–0.2 | 0.7–1.7 h | 0.06 h | written together; `pro1` closed 1 min after the other two |
| B | `pro3` 0.5–1.5, `sideSmallN` 0.3–0.8, `sideNoBlk` 0.3–0.8 | 1.1–3.1 h | 0.03 h | written together |
| C | `left1` 0.05–0.15, `left2` 0.05–0.1, `left3` 0.15–0.4, `leftLoop` 0.5–2, `sideNoLeft` 0.1–0.3, `sideNoVt` 0.03–0.1 | 0.9–3.1 h | 0.04 h | written together; `left2` closed last |
| D | `comb2` 0.4–1, `vtLoop` 0.2–0.5, `fold` 0.15–0.4 | 0.75–1.9 h | 0.07 h | written together |
| E | `sveTail` 0.5–2, `store` 0.4–1.2 | 0.9–3.2 h | 0.04 h | overlapping |
| Lead | `CodeWords` 0.1–0.5 | 0.1–0.5 h | under 0.1 h | with the CI check and its fixtures |

- **Agent time:** the five streams add up to 0.24 h. With the lead's session (0.6 h to the final theorem)
  the total is about 0.8 h, against 6–15 h estimated for the proofs and a stop at 28 h. No field came near
  its limit.
- **Why it was so far below the estimate.** The guessed "extra work" rows did not appear: the statements
  were already right after §8.5, and the kit (stores that change the base state of `Tr`, flat values per step,
  one loop generic in its registers) removed the work named for `pro1`, `left3`, `leftLoop` and `store`. The
  estimate treated these as separate costs per field.
- **What failed on the way:** the generic loop first ran for minutes, because register lookups nested;
  giving each step's values flat brought it to 5 s. The first kernel check of the bytes took 39 s; one pass
  over the bytes takes 6 s.
- **Not measured:** peak memory, except `StreamAPro1.lean` (4.9 GB).
- **Still open from §8.4:** review rounds (3–8 h, guessed), `row_sum`, the first-return corollary.
