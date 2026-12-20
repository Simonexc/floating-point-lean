#!/usr/bin/env bash
# Reproduce the torch.sum kernel extraction from the pinned PyTorch aarch64 wheel.
#
# Usage: tools/wheel/extract.sh [workdir]   (default workdir: .lake/work/wheel)
#
# Downloads torch-2.16.0+cpu cp312 manylinux_2_28_aarch64 (sha256 checked), unpacks
# torch/lib/libtorch_cpu.so, finds the float32 vectorized_inner_sum instances for each
# CPU capability and the cascade_sum<IdentityMap,float> loop callbacks, and writes
# disassembly listings to kernels/torch_sum/wheel/.
# Needs: curl, unzip, sha256sum, aarch64-linux-gnu-nm, llvm-objdump (LLVM >= 17), python3.
set -euo pipefail

REPO="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
WORK="${1:-$REPO/.lake/work/wheel}"
OUT="$REPO/kernels/torch_sum/wheel"
WHEEL="torch-2.16.0+cpu-cp312-cp312-manylinux_2_28_aarch64.whl"
URL="https://download.pytorch.org/whl/cpu/torch-2.16.0%2Bcpu-cp312-cp312-manylinux_2_28_aarch64.whl"
SHA="674cea895e38e9fe44baeb95554083576266e5a3aaa8edf67d2b1d89439dc03e"
LIB_SHA_EXPECTED="${LIB_SHA_EXPECTED:-}"   # optional: pin libtorch_cpu.so sha256 too

mkdir -p "$WORK" "$OUT"
cd "$WORK"
[ -f "$WHEEL" ] || curl -sSL -o "$WHEEL" "$URL"
echo "$SHA  $WHEEL" | sha256sum -c -
mkdir -p unpacked
[ -f unpacked/torch/lib/libtorch_cpu.so ] || (cd unpacked && unzip -q -o "../$WHEEL" 'torch/lib/libtorch_cpu.so' 'torch/version.py')
LIB="$WORK/unpacked/torch/lib/libtorch_cpu.so"
grep git_version unpacked/torch/version.py
sha256sum "$LIB"

NM="$WORK/nm_raw.txt"
[ -f "$NM" ] || aarch64-linux-gnu-nm -S "$LIB" > "$NM"

# name -> mangled symbol (anonymous-namespace symbols are local 't' in .symtab)
declare -A SYMS=(
  [vis_float_DEFAULT]='_ZN2at6native12_GLOBAL__N_120vectorized_inner_sumIfNS1_22InnerSumCastLoadPolicyINS_3vec7DEFAULT10VectorizedIfEES7_vEENS1_14CastLoadPolicyIffEENS1_19CastStoreAccumulateIffEEEEvPrPcllll'
  [vis_float_SVE128]='_ZN2at6native12_GLOBAL__N_120vectorized_inner_sumIfNS1_22InnerSumCastLoadPolicyINS_3vec6SVE12810VectorizedIfEES7_vEENS1_14CastLoadPolicyIffEENS1_19CastStoreAccumulateIffEEEEvPrPcllll'
)
# cascade_sum<IdentityMap,float,float> loop callbacks (function_ref::callback_fn), one per capability.
# They share one mangled name (anonymous namespace per TU); tell them apart by address range.
CB_MANGLED='_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll'
SUMK='_ZN2at6native12_GLOBAL__N_115sum_kernel_implERNS_14TensorIteratorE'

dis() {  # name start size
  local name=$1 start=$2 size=$3
  local stop=$(printf '0x%x' $((0x$start + 0x$size)))
  llvm-objdump -d --mattr=+sve,+sve2 --no-show-raw-insn \
    --start-address=0x$start --stop-address=$stop "$LIB" | sed -n '/^[0-9a-f]* </,$p' > "$OUT/$name.s"
  llvm-objdump -d --mattr=+sve,+sve2 \
    --start-address=0x$start --stop-address=$stop "$LIB" | sed -n '/^[0-9a-f]* </,$p' > "$OUT/$name.raw.s"
  printf '%-28s 0x%s..%s size=0x%s\n' "$name" "$start" "$stop" "$size"
}

for k in "${!SYMS[@]}"; do
  read -r a s _ < <(grep " ${SYMS[$k]}\$" "$NM")
  dis "$k" "${a#00000000}" "$s"
done
declare -A STUB
# Dispatch-table check: sum_stub::{DEFAULT,SVE128,SVE256} point at sum_kernel_impl of each TU.
aarch64-linux-gnu-readelf -r -W "$LIB" > "$WORK/relocs.txt"
for cap in DEFAULT SVE128 SVE256; do
  case $cap in DEFAULT) m='7DEFAULTE';; SVE128) m='6SVE128E';; SVE256) m='6SVE256E';; esac
  slot=$(grep "_ZN2at6native12DispatchStubIPFvRNS_14TensorIteratorEENS0_30sum_stub_DECLARE_DISPATCH_typeEE$m\$" "$NM" | awk '{print $1}')
  tgt=$(awk -v s="$slot" '$1==s && $3=="R_AARCH64_RELATIVE"{print $4}' "$WORK/relocs.txt")
  echo "sum_stub::$cap slot=0x${slot#00000000} -> 0x$tgt"
  STUB[$cap]=$tgt
done
# Assign each callback to the capability whose sum_kernel_impl (same TU) is nearest.
while read -r a s _; do
  best=; bd=
  for cap in DEFAULT SVE128 SVE256; do
    d=$(( 16#$a - 16#${STUB[$cap]} )); d=${d#-}
    if [ -z "$bd" ] || [ $d -lt $bd ]; then bd=$d; best=$cap; fi
  done
  dis "cascade_sum_float_loop_$best" "${a#00000000}" "$s"
done < <(grep " $CB_MANGLED\$" "$NM")

grep " $SUMK\$" "$NM" | awk '{print "sum_kernel_impl at 0x" $1 " size 0x" $2}'

python3 -I "$REPO/tools/wheel/insn_forms.py" "$OUT"/vis_float_DEFAULT.s "$OUT"/vis_float_SVE128.s \
  "$OUT"/cascade_sum_float_loop_SVE256.s > "$OUT/insn_forms.txt"
echo "wrote $OUT"
