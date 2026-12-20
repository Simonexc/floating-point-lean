#!/usr/bin/env bash
# Check every instruction word of the extracted torch.sum listings (and the extra forms in
# tools/wheel/probe_forms.s) against AlphaProof's Arm64.decode / execInstPure.
# Run tools/wheel/extract.sh first. Output: kernels/torch_sum/wheel/alphaproof_forms.md and
# .lake/work/wheel_lean/{result,extra}.tsv. Needs aarch64-linux-gnu-as, llvm-objdump, lake.
set -euo pipefail
REPO="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
O="$REPO/kernels/torch_sum/wheel"
W="$REPO/.lake/work/wheel_lean"
mkdir -p "$W"
L=("$O"/vis_float_DEFAULT.raw.s "$O"/vis_float_SVE128.raw.s "$O"/cascade_sum_float_loop_DEFAULT.raw.s
   "$O"/cascade_sum_float_loop_SVE128.raw.s "$O"/cascade_sum_float_loop_SVE256.raw.s)
python3 -I "$REPO/tools/wheel/alphaproof_check.py" "$W/Check.lean" "${L[@]}"
(cd "$REPO" && lake env lean "$W/Check.lean") > "$W/result.tsv"
python3 -I "$REPO/tools/wheel/form_table.py" "$W/result.tsv" "${L[@]}" > "$O/alphaproof_forms.md"

aarch64-linux-gnu-as -march=armv9-a+sve2 "$REPO/tools/wheel/probe_forms.s" -o "$W/probe_forms.o"
llvm-objdump -d --mattr=+sve,+sve2 "$W/probe_forms.o" > "$W/probe_forms.raw.s"
python3 -I "$REPO/tools/wheel/alphaproof_check.py" "$W/Extra.lean" "$W/probe_forms.raw.s"
(cd "$REPO" && lake env lean "$W/Extra.lean") > "$W/extra.tsv"
{
  echo "### Extra forms (tools/wheel/probe_forms.s)"
  echo
  echo "| instruction | AlphaProof |"; echo "|---|---|"
  awk -F'\t' '{st=$4=="none"?"MISSING (decode = none)":($5 ~ /^Exception/?"REJECTED: " $5:"supported"); print "| `" $3 "` | " st " |"}' "$W/extra.tsv"
} >> "$O/alphaproof_forms.md"
grep '^###' "$O/alphaproof_forms.md"
