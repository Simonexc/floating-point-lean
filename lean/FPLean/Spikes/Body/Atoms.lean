-- STATUS: EVIDENCE (not an approved statement)
import FPLean.Spikes.Body.Spec
import FPLean.Spikes.SveTail.Atoms

/-!
# Pinning `bodyWords` to the committed wheel disassembly (build-time checks)

As `Spikes/SveTail/Atoms.lean`: the `#guard`s fail the build unless
`kernels/torch_sum/wheel/vis_float_SVE128.raw.s` contains each of the 17 words of `bodyWords` at
its address `0x33dc530 + 4 k`, the backward branch targets `0x33dc530`, and the next address is
`0x33dc574`. (`kernels/torch_sum/wheel/bytes.sha256` binds that listing to the pinned wheel, T-11.)
-/

set_option autoImplicit false

namespace FPLean.Spikes.Body

open FPLean.Spikes.SveTail

#guard ((List.range 17).zipWith (fun k (w : BitVec 32) =>
    s!" {String.ofList (Nat.toDigits 16 (0x33dc530 + 4 * k))}: {hex8 w}") bodyWords).all
  (fun l => (rawSve128.splitOn l).length = 2)
#guard (rawSve128.splitOn " 33dc570: 54fffe01     \tb.ne\t0x33dc530 <").length = 2
#guard (rawSve128.splitOn "\n 33dc574: ").length = 2

end FPLean.Spikes.Body
