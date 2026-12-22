-- STATUS: EVIDENCE (not an approved statement)
import FPLean.Spikes.Cascade.Spec
import FPLean.Spikes.SveTail.Atoms

/-!
# Pinning `promWords` and `zl1Words` to the committed wheel disassembly (build-time checks)

As `Spikes/Body/Atoms.lean`: the `#guard`s fail the build unless
`kernels/torch_sum/wheel/vis_float_SVE128.raw.s` contains the 44 words of `promWords` at
`0x33dc580 + 4 k` and the 9 words of `zl1Words` at `0x33dc834 + 4 k` (`= 0x33dc580 + 4 (173 + k)`),
the two `b.ne` and the `b` target the addresses the proof uses, and the exit address `0x33dc630`
(`0x33dc580 + 4 · 44`) is the block-counter update.
-/

set_option autoImplicit false

namespace FPLean.Spikes.Cascade

open FPLean.Spikes.SveTail

#guard ((List.range 44).zipWith (fun k (w : BitVec 32) =>
    s!" {String.ofList (Nat.toDigits 16 (0x33dc580 + 4 * k))}: {hex8 w}") promWords).all
  (fun l => (rawSve128.splitOn l).length = 2)
#guard ((List.range 9).zipWith (fun k (w : BitVec 32) =>
    s!" {String.ofList (Nat.toDigits 16 (0x33dc580 + 4 * (173 + k)))}: {hex8 w}") zl1Words).all
  (fun l => (rawSve128.splitOn l).length = 2)
#guard (rawSve128.splitOn " 33dc5a4: 54000461     \tb.ne\t0x33dc630 <").length = 2
#guard (rawSve128.splitOn " 33dc5cc: 54001341     \tb.ne\t0x33dc834 <").length = 2
#guard (rawSve128.splitOn " 33dc854: 17ffff77     \tb\t0x33dc630 <").length = 2
#guard (rawSve128.splitOn "\n 33dc630: 8b060146     \tadd\tx6, x10, x6").length = 2
#guard 0x33dc580 + 4 * 44 = 0x33dc630
#guard 0x33dc580 + 4 * 173 = 0x33dc834

end FPLean.Spikes.Cascade
