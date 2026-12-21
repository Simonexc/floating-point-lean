# torch.sum L1 conformance on real AArch64 hardware

- Runner: GitHub `ubuntu-24.04-arm` (Neoverse-N2), CI run 50699988780 attempt 1, commit 432e84a.
- torch 2.16.0+cpu, git 3136e671; `torch.set_num_threads(1)`; capabilities SVE128 (auto) and DEFAULT
  (`ATEN_CPU_CAPABILITY=default`); both runs bit-identical.
- Cases: `tests/conformance/gen_sum_cases.py --seed 20261221`, 1,045,293 cases, 1.42·10^8 elements;
  sha256 of the case file identical on x86 and aarch64 (`cases.sha256`).
- Model: `lake exe torchsum_model --variant neon-wheel` (Lean, built only from AlphaProof `fpAdd`).

| torch run | model variant | mismatches |
|---|---|---|
| SVE128 (auto) | `neonWheel` | **0** (incl. NaN payloads) |
| DEFAULT | `neonWheel` | **0** (incl. NaN payloads) |
| SVE128 / DEFAULT | `neon` (source operand order) | 263, all NaN-payload-only |

So the wheel's commuted operands (identified from the disassembly) are confirmed on hardware, and the
source-order model differs only in which NaN payload propagates.
