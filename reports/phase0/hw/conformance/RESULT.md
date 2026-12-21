# torch.sum L1 conformance on real AArch64 hardware

- Runner: GitHub `ubuntu-24.04-arm`, **Neoverse-V3** (`hardware.txt` of the run; corrected 2026-12-21,
  earlier text said N2), CI run 50699988780 attempt 1, commit 432e84a. Re-run on Neoverse-N2 against
  the committed Lean model: see `reports/phase1/hw/`.
- torch 2.16.0+cpu, git 3136e671; `torch.set_num_threads(1)`; capabilities SVE128 (auto) and DEFAULT
  (`ATEN_CPU_CAPABILITY=default`); both runs bit-identical.
- Cases: `tests/conformance/gen_sum_cases.py --seed 20261221`, 1,045,293 cases, 1.42·10^8 elements;
  sha256 of the case file identical on x86 and aarch64 (`cases.sha256`).
- Model: `lake exe torchsum_model --variant neon-wheel` (Lean, built only from AlphaProof `fpAdd`).

| torch run | model variant | mismatches |
|---|---|---|
| SVE128 (auto) | `neonWheel` | **0** (incl. NaN payloads) |
| DEFAULT | `neonWheel` | **0** (incl. NaN payloads) |
| SVE128 / DEFAULT | `neon` (source operand order) | 123,701, all both-NaN: 14,625 sign only, 109,076 payload (55,413 also sign), 0 quiet bit, 0 non-NaN |

So the wheel's commuted operands (identified from the disassembly) are confirmed on hardware, and the
source-order model differs only in which NaN (sign and payload) propagates. Earlier text said 263
mismatches; the re-run of the comparison (`compare_sum.py`, now with NaN classes) gives 123,701.
