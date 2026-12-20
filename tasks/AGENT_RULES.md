# Rules for subagents working in this repo (Phase 0/1)

Repo: /home/szymon_trochimiak/floating-point-lean. Read PLAN.md §2 and tasks/PHASE0_1.md §1 first.

- Do NOT git commit, push, or change branches. The orchestrating session commits your files.
- Do NOT edit: vendor/** (pinned AlphaProof Code), lean/FPLean.lean (root import file), .github/**,
  lakefile.toml (unless your brief explicitly allows a single new stanza), TRUSTED.md, LOG.md,
  VERSIONS.md. Propose changes to those in your final report instead.
- Lean: toolchain v4.36.0, Mathlib v4.36.0, AlphaProof `Arm64.*`, `AsmCore.*` and `ProofLib.*`
  are already built. Check a file with `lake env lean <file>`; build a module of ours with
  `lake build FPLean.X.Y` (only your own modules; never a bare `lake build`, other agents share
  `.lake`). Measure heavy runs with `/usr/bin/time -v` (report peak RSS). At most 2 heavy Lean
  processes at a time per agent. Put logs under `.lake/work/<your-area>/`.
- Forbidden in Lean code under lean/: sorry, admit, native_decide, decide +native, bv_decide,
  implemented_by, extern, new axiom. `decide +kernel`, `simp`, `omega`, `grind`, `norm_num` are fine.
  Check the axioms of your top theorems with `#print axioms` (allowed: propext, Classical.choice,
  Quot.sound). Remove `#print`/`#eval` noise before finishing, or keep them in test files only.
- Statements (specs/contracts/T1/T2/bridge statements) go in files under `lean/FPLean/**/Spec*.lean`
  or `Statements/` with first line `-- STATUS: PROPOSED (not approved)`. Proofs go in separate files.
  Never weaken a statement to make a proof go through; if a statement is wrong, write a new version
  and explain why in your report.
- Decline rather than guess: if something is not modelled, say so.
- Bias to evidence: when a proof fails repeatedly, first test the model/statement concretely
  (`decide +kernel` on instances, executable checks), then look for a missing lemma, then push.
- Downloads go in their own empty directory under `.lake/work/`; run Python on them with `-I`.
- Final report: what you produced (file list), what is proved (theorem names), what failed and why,
  wall-clock hours, approximate tokens, number of attempts per proof, peak RSS. Be honest and terse.
