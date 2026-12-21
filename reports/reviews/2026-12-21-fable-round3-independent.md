# Round-3 review (Fable, independent of the VM session): `e4bd0d0..78a1f30`

Run by the orchestrating session on 2026-12-21, read-only, on commit `78a1f30`.

**Verdict: ANOTHER FIX ROUND NEEDED.** It is a short round: text fixes plus three small gate
hardenings, with no proof work.

## Checks run

- `ci/gate_fixtures/run.sh` run locally: all 24 scalar, trap and lint cases behave as required.
- `AxiomAuditLib` compiled on Lean 4.36. `DefProof.lean` fails the audit, and so do these variants:
  an `opaque`, an instance, a `def` hiding `sorryAx`, and `implemented_by` with `lcProof`.
- CI runs:
  - 50830272336 (`78a1f30`, on N2): green.
  - 50809777974 (the plant): every gate fails, and the failures match `gate_selftest.txt`.
  - 50809788925 (the revert): green.
- Rattle: the six documents read at `3237c14`. Every quotation in `novelty.md` is verbatim, and its
  verdicts are fair.

## Resolution of round 2

- **RESOLVED:** B5, B7, S6, F-4, F-5, S7, N-7, N-1, N-2, S8, N-10, S9 (as a draft), S10, S11, S12, S4,
  F-2, F-3, N1, N3–N6, N-8, and brief items 4, 5 and 7.
- **PARTIAL (blocking):** B6 / F-1. See R3-1.
- **PARTIAL:** the decision list (brief item 6). See the last section.

## Blocker

**R3-1.** The false claim that the post "is checked at the first returned state only" survives in two
places:
- `reports/phase1.md:54`, the §2 T-4 row;
- `lean/FPLean/Kernels/TorchSum/Spec.lean:266`, the `VisContract` docstring, which is in a hashed file.

`reports/phase1.md:336` repeats it as history; mark it superseded.

## Should-fix

**R3-2. A red full regeneration can be followed by a green head.**
- `ci.yml:88-90` diffs against `github.event.before`, which is not the last commit whose full
  regeneration passed.
- Example: commit A changes the model with a hand-edited hash and a stale unsampled chunk, and the full
  job goes red. A docs-only commit B on top is then fully green.
- `ci/model_deps_changed.sh` also omits `ci.yml` and itself from the dependency list. A failing
  `model_hash.py --list` shrinks the list without warning.
- No plant sits in a chunk outside the fast sample.

**R3-3. The trap scan on wheel listings checks the mnemonic text, not the instruction word.**
- `wheel_bytes.py` checks words and `no_trap_insns.sh` greps text, and nothing ties the two.
- A listing with the word `d4000001` and the text `nop` passes both checks.
- `.word` is not treated as undecodable.

**R3-4. A type hash can cover only part of a type.** `pp.all` printing at the default `pp.maxSteps`
can insert `⋯` in place of subterms (reproduced on Lean 4.36). Raise the limit, and fail when `⋯`
appears.

**R3-5. Some headline types use definitions in unhashed proof files:**
- `NoUFC` in `Proofs/SpecialV2_1.lean`;
- `wZeros`, `wSNaN`, `wMax`, `wNegZeros` in `MutantsV2`;
- `s10b`, `s10x` and `wInf`;
- `RestrictedAt`, `SveP` and `RReachesExt` in `PrefixP.lean`.

Redefining `NoUFC := True` would trip no gate. Hash these files or move the definitions.

## Notes (cosmetic)

`phase1.md`:
- stale counts at `:25-27`: now 2,287 theorems plus 861 other declarations, and four fixtures;
- §2 has no T-11 row;
- `:60`, the T-10 row, does not state its two-witness limit;
- `:309-311` still lists the wheel sha chain as open, and the depthNZ item is now decision 2;
- the §10 runs table lacks the `78a1f30` runs.

Elsewhere:
- `contract_v2.md:271-272`: the root imports are said to be still to come, but they are added;
- `SpecV2_1.lean:35-39`: the unproved ∞ clause is called "true"; say "believed".

## Decision list (`phase1.md` §7)

It is complete, and nothing in it is agent-fixable. Corrections:

- **Decision 3 is missing an option:** keep the judgment, add an entry hypothesis that x30₀ is not
  executable (or lies outside the function), and prove first-return as a corollary. The vendor has the
  `pureMem` lemma (`Equivalence/Proofs/NoSvcTrace.lean:2149`,
  `steps_to_stepsUntil_subroutineStop`); it would need porting to `StepExt`.
- **Decision 1(b) mis-states the FPSR mask.** The mask is in the binary `visContractPost`, not in the
  model-level v2.1. It belongs under decisions 4 and 5.
- **T-11 is new this round.**

## Recommendations

1. v2.1.
2. Freeze `refDepthD`.
3. The new option, as a Phase 2 corollary; accept (a) until then.
4. Do not approve the binary statements yet; target the v2.1 shape.
5. FPSR mask 0x19, with the v2.1 binary shape.
6. Approve T-3, T-5 (spikes), T-7 and T-8. Approve T-4 after R3-1 and T-11 after R3-3. Keep T-6, T-9
   and T-10 proposed.
7. Segment-and-glue, after the two spikes.
8. Fund the spikes only.
9. Approve the scope.
10. Approve skeleton v2.
11. Approve the other statements as listed.
12. Accept the CI binding after R3-2.
13. A protected ref, on approval.
14. Confirm the commit rule.
