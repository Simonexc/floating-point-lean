# Round-4 review (independent, second reviewer): `78a1f30..8288da0`

**Verdict: READY FOR OWNER.** The reviewer found no blocking agent-fixable item. The other round-4 review found three
blockers (B13–B15) that this review missed. The orchestrator confirmed two of them: the wheel negative controls are
vacuous, and the mask is `0x15`, not `0x19`. So round 4 proceeds as a short fix round.

This review was read-only on `8288da0`: no full `lake build`, no edits.

## What was run

- **Trap scan.** `d4000001 .word 0xd4000001` and `d4000001 nop` are both rejected, and the clean listing passes.
  - There is no local AArch64 objdump, so a shim was used. It exercises only the word masks; the undecodable path was
    checked only from the CI log.
- **Model-deps decision.** With a `git diff` that exits 128, the script prints `true`. A malformed, unknown or absent
  verified commit also gives `true`.
- **Multiline imports.** `import\n  Lean` is handled.
- **Headline pinning.** The `UnpinnedDef` fixture and a custom structure/projection fixture both fail as expected, and
  the type prints with no `⋯`.
- **Statement hashes.** All 43 match.
- **CI.**
  - 50883765961 and 50874609715 are green.
  - Plant run 50864202601 failed as intended: shard 9 failed on chunk 57, along with the audit, types, statements, lint,
    fixtures and the ARM missing-listing check.

## Resolution of round-3 findings

| Finding | Verdict |
|---|---|
| B8 / R3-1 first-return wording | RESOLVED |
| B9 / R3-3 trap words | RESOLVED |
| B9 wheel manifest | RESOLVED. The other review shows the negative controls are vacuous (B14). |
| B9 pinned install | RESOLVED |
| B10 / R3-2 | RESOLVED. The other review shows single-query and bare-newline import escapes (B13). |
| B10 worker exit status | RESOLVED. The other review shows enumeration shortening (B13). |
| R3-4 `⋯` | RESOLVED |
| B11 / R3-5 | RESOLVED |
| N-2 header exemption | RESOLVED |
| Required-list additions | RESOLVED |
| S13 ∞ clause | RESOLVED. The other review shows the condition is sufficient, not necessary (B15). |
| B12 TRUSTED claims | RESOLVED |
| S14 | PARTIAL (N1) |
| S15 Rattle | RESOLVED |
| Lint | RESOLVED as briefed. Residual escapes in N3. |
| Brief items 6 and 7 | RESOLVED |

## Findings (all AGENT-FIXABLE, non-blocking per this reviewer)

**Should-fix**

- **N1.** The "Not yet wired in" paragraph at `reports/phase1/contract_v2.md:406-409` is false: v2.2 is imported,
  required and hashed.
- **N2.** "Proved for every variant" at `phase1.md:236` and `:504` is too broad. `torchSumContractV2_2` needs
  `v.IsNeonFamily`.

**Notes**

- **N3.** Lint escapes, all accepted by Lean 4.36:
  - `axiom«foo» : False`;
  - an axiom after the raw string `r#"a " b"#`;
  - an axiom after the char literal `'\"'`.

  The audit is authoritative for `FPLean.*`, so this affects only `tests/` and `ci/*.lean`.
- **N4.** `model_hash.py` imports are ASCII-only. Fail on `«` or any non-ASCII character in the header.
- **N5.** External constants are not in the statement tripwire. Hash the vendor gitlink, `lake-manifest.json`,
  `lean-toolchain` and `kernels/torch_sum/wheel/bytes.sha256`.
- **N6.** The comment at `ci/check_model_binding.sh:14-16` is stale.
- **N7.** `phase1.md:278` and `:287` should reference `contract_v2.md` §5, not §8.
- **N8.** The undecodable regex at `aarch64_words.py:135` lacks `\.word|\.long|\.byte`.
- **N9.** `VERSIONS.md` lacks the torch wheel URL and shas and the binutils version.
- **N10.** The §11 runs table lacks the `8288da0` runs.
- **N11.** `Expr.proj` is not walked. No practical gap was found.

## Owner-decision list (§7)

The list is complete, and nothing agent-fixable is disguised as a decision. Item 14 can be dropped.

Two items are missing or imprecise:
- **Decisions 12 and 13.** Add whether the marker ref pattern `ci-results/model-full-ok-*` is protected.
- **Decision 3a(iii).** Cite `subroutine_ok_stepsUntil_of_sentinel_lr_proof` (`Arm64/Testing/Proofs/SpecAdequacyKit.lean:854`)
  as the closer vendor lemma.

Recommendations per decision:

| § | Recommendation |
|---|---|
| 1 | v2.2 (strictly stronger, proved at model level). |
| 2 | Freeze `refDepthD`. |
| 3 | 3a: (i) now, and (iii) as a Phase 2 corollary under "`x30₀` not executable". 3b and 3c: residuals. |
| 4 | Do not approve yet. Target the v2.2 binary shape, and keep the 48-bit bound derived. |
| 5 | Mask 0x19 (as worded). The other review shows the correct value is `0x15`. 5a: defer. |
| 6 | Approve T-3, T-5 (spikes), T-7 and T-8; T-4 with decision 3; T-11 now. Keep T-6a–f, T-9 and T-10 proposed. Confirm 6a. |
| 7 | Segment-and-glue after the two spikes. |
| 8 | Fund the two spikes only. |
| 9 | Approve. |
| 10 | Approve, and retain `SumT1Trusted`. |
| 11 | Approve. 11a: evidence. |
| 12 | Accept as implemented. |
| 13 | Protected ref on approval, covering the marker refs too. |
| 14 | No decision needed. |

## Limits

- No full Lake build and no local AArch64 disassembler.
- The wheel was not downloaded.
- The `main` run of `8288da0` was unfinished.
