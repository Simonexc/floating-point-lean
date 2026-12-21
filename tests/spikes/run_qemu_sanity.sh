#!/usr/bin/env bash
# Sanity check (not a proof, not a hardware oracle): run the committed spike objects under
# qemu-aarch64 and compare result bits and FPSR[7:0] against the Lean model on seeded random inputs.
# Usage: tests/spikes/run_qemu_sanity.sh [N_ADD=5000] [N_SUM=3000] [SEED=20261220]
set -euo pipefail
cd "$(dirname "$0")/../.."
NA=${1:-5000}; NS=${2:-3000}; SEED=${3:-20261220}
W=.lake/work/spikes; mkdir -p "$W"
CC=aarch64-linux-gnu-gcc
$CC -O1 -static tests/spikes/harness_add.c kernels/spike_add/add.o -o $W/h_add
for k in spike_sum/sum spike_sum_unroll2/sum_unroll2 spike_sum_n2/sum_n2; do
  $CC -O1 -static tests/spikes/harness_sum.c kernels/$k.o -o "$W/h_$(basename $k)"
done
lake build cosim_model FPLean.Spikes.Sum.SpecModel >/dev/null
python3 tests/fp_cosim/gen_cases.py "$NA" "$SEED" > $W/add_cases.txt
qemu-aarch64 $W/h_add < $W/add_cases.txt > $W/add_qemu.txt
.lake/build/bin/cosim_model < $W/add_cases.txt > $W/add_model.txt
cmp $W/add_qemu.txt $W/add_model.txt && echo "add: $(wc -l < $W/add_cases.txt) cases match (fpAdd fpFormat32 .RNE)"
python3 tests/spikes/gen_sum_cases.py "$NS" "$SEED" > $W/sum_cases.txt
lake env lean --run tests/spikes/SumModel.lean < $W/sum_cases.txt > $W/sum_model.txt
for k in sum sum_unroll2 sum_n2; do
  qemu-aarch64 "$W/h_$k" < $W/sum_cases.txt > "$W/${k}_qemu.txt"
  cmp "$W/${k}_qemu.txt" $W/sum_model.txt && echo "$k: $(wc -l < $W/sum_cases.txt) arrays match (sumModel, sumFlags)"
done
# NEON vsum (kernels/spike_vsum/vsum.o, loop contains fadd v0.4s): model vsumModel/vsumFlags.
$CC -O1 -static tests/spikes/harness_vsum.c kernels/spike_vsum/vsum.o -o $W/h_vsum
lake build FPLean.Spikes.VSum.SpecModel >/dev/null
python3 tests/spikes/gen_vsum_cases.py "${NV:-5000}" "$SEED" > $W/vsum_cases.txt
lake env lean --run tests/spikes/VSumModel.lean < $W/vsum_cases.txt > $W/vsum_model.txt
lake env lean --run tests/spikes/VSumModel.lean corder < $W/vsum_cases.txt > $W/vsum_model_c.txt
qemu-aarch64 $W/h_vsum < $W/vsum_cases.txt > $W/vsum_qemu.txt
cmp $W/vsum_qemu.txt $W/vsum_model.txt && echo "vsum: $(wc -l < $W/vsum_cases.txt) arrays match (vsumModel, vsumFlags)"
echo "vsum: C-operand-order lane fold differs from the binary on $(paste -d' ' $W/vsum_qemu.txt $W/vsum_model_c.txt | awk '($1 "") != ($3 "")' | wc -l) arrays (NaN payloads)"
