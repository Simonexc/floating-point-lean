# torch.sum L1 conformance at level_power = 5 (review follow-up)

- Runner: GitHub `ubuntu-24.04-arm`, Neoverse-N2 (`hardware.txt` of the run), CI run 50704564773, commit 05163df; torch
  2.16.0+cpu (git 3136e671), 1 thread, SVE128 (auto) and DEFAULT.
- Cases: `gen_sum_cases.py --lp5-only` (seed 20261221). 16 cases with n from 16,777,248 (2^24+32) to
  33,556,907 (just above 2^25), in the kinds wide/mix/spec/canc. **326,031,569 elements** in total
  (corrected 2026-12-21; this line used to say "4.6·10^8" and "to 2^25"; recount: `gen_sum_cases.py
  --lp5-only | awk '{s+=$2} END {print s}'`). The case-file sha256 is identical on x86 and
  aarch64 (`1e53aef2…`).
- Model: `torchsum_model --variant neon-wheel`, 33 min single-core on the VM.
- **Result: 0 mismatches** for both SVE128 and DEFAULT.
- Not covered: `level_power ≥ 6` (n > 2^28). Model outputs are committed beside the torch outputs
  (`model_neonWheel.txt`, `torch_*.txt`, byte-identical).
