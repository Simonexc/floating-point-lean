# Task brief: Checkpoint 1 corrections, round 2 (VM session)

Written 2026-12-21 by the orchestrating session. The owner asked for a fix/review loop: you fix, two
independent reviewers check, and this repeats until the reviews are clean or only owner decisions
remain. Round 1 (`tasks/CP1_FIXES.md`) is merged into `main` at `e4bd0d0`.

The round-2 reviews are:
- `reports/reviews/2026-12-21-astra-round2.md`: another fix round needed; B5–B7, S6–S12, N4–N6.
- `reports/reviews/2026-12-21-fable-round2-independent.md`: ready for the owner after clean-up;
  F-1–F-5, N-1–N-10.

Read both in full. Where they overlap, do the stricter fix.

All rules of `tasks/PHASE0_1.md` §1 and `PLAN.md` §2 apply. New rules for this round:
- **Commit messages name no reviewer.** Write "independent review", not "Astra" or "Fable" (Fable
  N-8). Leave existing commits alone; never rewrite history.
- **Statements whose meaning would change are owner decisions.** You may draft a new PROPOSED version
  beside the old one, with proofs, so that the owner can choose. Never edit the meaning of an existing
  statement.

Start by fast-forwarding `vm/work` to `origin/main`. Then do the items below in order.

## Items

1. **Gates fail closed. These are Astra's blockers; do them first.**
   - **B5:** replace the scalar `awk` comparison in `.github/workflows/ci.yml` with an exact byte
     comparison that also checks record counts. Add a negative fixture for each mismatch Astra found:
     `042570e0`→`00042570` and `61e55830`→`61e55831`.
   - **B7:** `no_trap_insns.sh` must fail when the disassembler fails or is missing, and when it sees an
     undecodable word (`.inst`/`udf`). Add a negative fixture. Note in TRUSTED.md where calls leave the
     scanned region.
   - **S7:** the audit must check every declaration in `FPLean.*`, not only theorems: `def`, `opaque`
     and instances too. Extend the lint to `sorryAx`. Add a fixture with
     `def bad : False := sorryAx False false` that must fail.
   - **S6/F-4/F-5:**
     - Move `ScheduleCertifiesV2` into a STATUS-headed, hashed statement file without changing its
       meaning.
     - Make the required-theorem check compare each headline theorem's **type** against a recorded
       hash, not only its name.
     - Add the missing names from Fable F-5, plus the binary implication theorems.
   - **N-1/N-2:**
     - Lint `tests/**/*.lean` and `ci/*.lean`.
     - Fail if any `lean/**/Spec*.lean`, `T1*.lean` or `Trusted/*.lean` lacks a STATUS header.
     - Hash the `Spikes/*/Atoms.lean` files.
   - **S8:**
     - Separate offline experiments from mandatory CI.
     - Assert both intended torch capabilities unconditionally.
     - Require full regeneration when any dependency of the model changes; the hash plus sample stays
       only as a fast path. Add a manual or weekly full-regeneration workflow.
   - Rerun the planted-mismatch self-test for **every** gate, including the scalar and trap gates, then
     revert. Record the runs.
2. **Trusted-base wording and evidence (B6/F-1, S11, S12).**
   - Correct T-4 and the `Judgment.lean` docstring:
     - every path reaches some state satisfying `Returned ∧ CC ∧ post`;
     - this is not the first return;
     - zero-step success is possible when `x30₀ = entry`.

     Whether first-return semantics are required is an owner decision; list it.
   - Add a distinct TRUSTED row for the wheel → bytes link. CI must check the recorded wheel and
     `libtorch_cpu.so` sha256.
   - Correct T-10's witness claim and T-6d (exclude n = 0).
   - Prove P preservation for a prefix restricted to non-SVE, non-SVC instructions plus vector FADD
     (Astra S12), and instantiate one concrete prefix → tail → re-entry composition. Time-box: 4 agent-hours.
     If it does not close, write down exactly what blocks it.
3. **Evidence and report text (F-2, F-3, S4, N1, N3, N4–N6).**
   - Fix every stale or overstated passage both reviews list, including:
     - "every one listed is proved";
     - "v1 unchanged";
     - the CPU attributions in `phase0.md` and `LOG.md`;
     - 1,022,984 cases with n ≤ 200;
     - the FADDA patterns that have no active lane;
     - the `0x73800000` ulp remark;
     - the unqualified `x + ±0 = x`;
     - the reversed v1 docstring;
     - the withdrawn estimate in `sve_spike.md`;
     - the obsolete import and hash instructions in `contract_v2.md`.
   - Remove the depth-3 suggestion in `contract_v2.md`, citing Astra's counterexample S10
     (`x = [1,b,b,b]`, `o = b`, `b = 0x33800001`). Verify it in Lean as a theorem if that is cheap.
4. **Options for the owner on special values and FPSR (S9, N-6). Draft only; do not change v2.**
   - Write `TorchSum/SpecV2_1.lean`, PROPOSED, beside v2. It should state:
     - the ∞ sign whenever opposite-sign overflow is impossible (fixes `[+∞, maxFinite, 0, 0]`);
     - `+0` for all-signed-zero input whatever `o` is, or explain why the binary can return −0;
     - UFC never set, if you can prove binary32 addition under FPCR = 0 never raises UFC. Otherwise
       give a concrete case where it does.
   - Prove the model level of whatever holds.
   - Add v2 mutant kills: −0 on zeros, sNaN out, −∞ for `[+∞,0,0,0]`.
   - Write up v2 → v2.1 as a table in `reports/phase1/contract_v2.md`.
5. **Novelty: Rattle.**
   - Anthropic released Rattle on 2026-12-17 (`https://github.com/anthropics/rattle`). It is a
     Rust-like language with the AnTT proof assistant, verified down to x86-64 bytes; its ray tracer
     bounds IEEE 754 rounding error, and it has AVX2/AVX-512 kernels.
   - Read its README, `rattle/docs/THREAT_MODEL.md`, `x86-model/README.md`,
     `x86-model/x86/docs/CLAIM.md` and the ray tracer's README.
   - Add a section to `reports/phase0/novelty.md`: what Rattle does, and what we still do that it does
     not. Ours is an existing GCC-built production binary rather than one from its own compiler, on
     AArch64/SVE, with bit-exact T1 plus T2. Check each of these against its docs; do not trust this
     brief.
   - Adopt its CLAIM.md practice in TRUSTED.md: for each trusted row, say what is tested, on which CPU
     models (N2 or V3), and what is never tested.
6. **Owner decisions list.** Rewrite `reports/phase1.md` §7 as one consolidated, numbered list. Merge
   the owner decisions of both round-2 reviews, each with the options, the reviewers'
   recommendations, and yours. Decisions only; no fixable items may remain in it.
7. **Close.**
   - Green CI on the head commit.
   - Log costs in `LOG.md`.
   - Do **not** run your own Fable review this round; the orchestrator runs both reviews.
   - Stop. Do not start Phase 2.
