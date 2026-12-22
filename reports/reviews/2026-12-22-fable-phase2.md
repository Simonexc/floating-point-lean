# Independent review of the Phase 2 flagship proof (vm/work 5adec88)

**Verdict: CONFIRMED WITH CAVEATS.** No blocker. Read-only; the rebuild and external checkers were run separately.

1. **Meaning (note).** The statement is not vacuous. `StepReachesExt` (`Trusted/ISAExt.lean:160-168`) needs either the outcome, or a running state with at least one successor where every successor reaches the outcome.
   - Divergence is excluded. A fault gives `.Exception` and an undecodable, unmapped or misaligned fetch gives `.Halted`; neither is an outcome.
   - Only `svc` is nondeterministic, and all its successors must reach. The panic, exit and OOM outcomes are `False`.
   - The existential result is fixed by the output bytes in memory. FPSR is a full 32-bit equality.
   - Already disclosed limits: eventual rather than first return, zero steps allowed, `Returned` is only `pc = x30₀ ∧ sp = sp₀`.
2. **What a real call must meet (note).** `x4 = 1`; the output is `rw` and separate from the input (no in-place aliasing); 176 stack bytes; VL = 128; the signal-state invariant; unlimited AS, DATA and FSIZE limits; FPCR = 0 (T-9, proposed).
3. **should-fix: non-vacuity is machine-checked only at n = 4.** `wState_hyps` has exactly the hypotheses, for `pinnedCode`, and `pinned_run` applies the headline directly. For larger n, inspection found nothing that could make the hypotheses clash. A witness at n = 100 or for all n would close this.
4. **should-fix: `tools/checks/pinned_code.py:27-28` can accept a crafted wrong literal,** because its comment stripping differs from Lean's lexer. The committed literal is correct, and its file hash is pinned.
5. **Wheel link (note).** Not checked here for lack of the wheel. A truncated function would make the proof fail.
6. **Kit and streams (note).** Nothing smuggled in: no banned construct, macros wrap only `refine` or `simp only`, and each field takes only its code words. The work was easy because the skeleton already existed and what remained was symbolic execution of straight-line code and loops.
7. **should-fix: merge.** 5adec88 does not descend from main's c3c072b (the `approved/cp2` switch), so its approved-statement check still used cp1. The statement files are identical.
8. **should-fix: wording.** `reports/statement_review_T1V2_SVE128.md` §2 calls the binary contract v2.2 approved; it is PROPOSED. The LOG cost table cannot be audited and should be labelled as harness-reported.
