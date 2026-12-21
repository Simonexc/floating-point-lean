#!/usr/bin/env bash
# Check that the Lean code atoms in lean/FPLean/Spikes/*/Atoms.lean splice exactly the function
# bytes of the committed objects: .text file offset/size, the function symbol at .text+0 covering
# all of .text, and no .text relocations (.eh_frame relocations are irrelevant). Usage: tests/spikes/check_atoms.sh
set -euo pipefail
cd "$(dirname "$0")/../.."
check() { # obj sym off size atomsfile
  local obj=$1 sym=$2 off=$3 size=$4 lean=$5
  local sec; sec=$(llvm-readelf -S "$obj" | sed 's/\[ *[0-9]*\]//' | awk '$1==".text"{print $4, $5}')
  [[ "$sec" == "$(printf '%06x %06x' "$off" "$size")" ]] || { echo "FAIL $obj .text: $sec"; exit 1; }
  local s; s=$(llvm-readelf -s "$obj" | awk -v n="$sym" '$8==n{print $2, $3, $4, $5}')
  [[ "$s" == "$(printf '%016x %d FUNC GLOBAL' 0 "$size")" ]] || { echo "FAIL $obj symbol: $s"; exit 1; }
  [[ -z "$(llvm-readelf -r "$obj" | grep "'.rela.text'" || true)" ]] || { echo "FAIL $obj has .text relocations"; exit 1; }
  grep -q "include_bytes% \"../../../../$obj\" $(printf '0x%x' "$off") $size" "$lean" \
    || { echo "FAIL $lean does not splice $obj at $off/$size"; exit 1; }
  echo "ok $obj: $sym = .text[$off, +$size), no relocs, spliced by $lean"
}
check kernels/spike_add/add.o add 64 8 lean/FPLean/Spikes/Add/Atoms.lean
check kernels/spike_sum/sum.o sum 64 28 lean/FPLean/Spikes/Sum/Atoms.lean
check kernels/spike_sum_unroll2/sum_unroll2.o sum 64 88 lean/FPLean/Spikes/SumUnroll2/Atoms.lean
check kernels/spike_sum_n2/sum_n2.o sum 64 148 lean/FPLean/Spikes/SumN2/Atoms.lean
check kernels/spike_vsum/vsum.o vsum 64 224 lean/FPLean/Spikes/VSum/Atoms.lean
