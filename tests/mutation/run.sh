#!/usr/bin/env bash
# Mutation smoke (Phase 1 item 6): rebuild the binary mutants of kernels/spike_sum/sum.o from
# tests/mutation/*.s, check them against the committed objects (whose bytes the Lean atoms in
# lean/FPLean/Mutation/Atoms.lean include), run original and mutants under qemu-aarch64 on the
# counterexamples (cases_ce.txt) and on seeded random arrays, and compare with the Lean model
# sumModel (tests/spikes/SumModel.lean, the exact spec definition). qemu is not hardware.
# Usage: tests/mutation/run.sh [N_RANDOM=2000] [SEED=20261221]
set -euo pipefail
cd "$(dirname "$0")/../.."
N=${1:-2000}; SEED=${2:-20261221}
W=.lake/work/mutation; mkdir -p "$W"
M=tests/mutation
MUTS="m1_fsub m2_nminus1 m3_swap m4_wrongreg"
text() { llvm-objcopy -O binary --only-section=.text "$1" "$2"; }
# 1. Re-assemble, compare with committed objects, check .text layout (offset 0x40) for include_bytes%.
for f in orig $MUTS; do
  clang --target=aarch64-linux-gnu -c "$M/$f.s" -o "$W/$f.o"
  text "$W/$f.o" "$W/$f.text"; text "$M/$f.o" "$W/$f.committed.text"
  cmp -s "$W/$f.text" "$W/$f.committed.text" || { echo "FAIL: $f.o .text differs from $f.s"; exit 1; }
  llvm-readelf -S "$M/$f.o" | grep -qE '\.text +PROGBITS +0+ 000040 ' || { echo "FAIL: $f.o .text not at 0x40"; exit 1; }
done
text kernels/spike_sum/sum.o "$W/sum.text"
cmp -s "$W/orig.text" "$W/sum.text" && echo "orig.s re-assembles to kernels/spike_sum/sum.o .text (byte-identical)" \
  || { echo "FAIL: orig.s != sum.o"; exit 1; }
# 2. Link each into the qemu harness.
for f in orig $MUTS; do
  aarch64-linux-gnu-gcc -O1 -static tests/spikes/harness_sum.c "$M/$f.o" -o "$W/h_$f"
done
# 3. Lean model on the counterexamples and on random arrays (n >= 1: m2 faults on n = 0).
lake build FPLean.Spikes.Sum.SpecModel >/dev/null
python3 tests/spikes/gen_sum_cases.py "$N" "$SEED" | awk '$1 >= 1' > "$W/rand.txt"
for c in ce rand; do
  in=$M/cases_ce.txt; [ $c = rand ] && in=$W/rand.txt
  lake env lean --run tests/spikes/SumModel.lean < "$in" | cut -d' ' -f1 > "$W/${c}_model.txt"
  for f in orig $MUTS; do
    qemu-aarch64 "$W/h_$f" < "$in" | cut -d' ' -f1 > "$W/${c}_$f.txt" || echo "($f crashed on $c inputs)"
  done
done
# 4. Report.
echo "counterexamples (cases_ce.txt): input | sumModel | orig | m1_fsub m2_nminus1 m3_swap m4_wrongreg"
paste -d'|' <(cut -c1-40 $M/cases_ce.txt) "$W/ce_model.txt" "$W/ce_orig.txt" \
  <(paste -d' ' "$W/ce_m1_fsub.txt" "$W/ce_m2_nminus1.txt" "$W/ce_m3_swap.txt" "$W/ce_m4_wrongreg.txt")
cmp -s "$W/ce_orig.txt" "$W/ce_model.txt" && echo "orig == sumModel on all counterexamples"
nr=$(wc -l < "$W/rand.txt")
cmp -s "$W/rand_orig.txt" "$W/rand_model.txt" && echo "orig == sumModel on $nr random arrays"
for f in $MUTS; do
  d=$(paste "$W/rand_$f.txt" "$W/rand_model.txt" | awk '($1 "") != ($2 "")' | wc -l)
  echo "$f: differs from sumModel on $d / $nr random arrays"
done
