-- STATUS: EVIDENCE (not an approved statement)
import FPLean.Spikes.Integration.Small
import FPLean.Spikes.SveTail.Atoms

/-!
# Pinning `entryWords`, `reloadWords`, `countWords`, `noTailWords`, `epiWords`, `comb1Words` to the committed wheel disassembly (build-time checks)

As `Spikes/Body/Atoms.lean`: the `#guard`s fail the build unless
`kernels/torch_sum/wheel/vis_float_SVE128.raw.s` contains each word at its address (`entryWords` at
`0x33dc500 + 4 k`, `reloadWords` at `0x33dc574 + 4 k`, `countWords` at `0x33dc630 + 4 k`, `noTailWords` at `0x33dc8d4 + 4 k`,
`epiWords` at `0x33dc818 + 4 k`, `comb1Words` at `0x33dc6cc + 4 k`) and the
block counter's branch targets `0x33dc500`. (`bodyWords`, `promWords` and `zl1Words` are pinned by
the spikes' `Atoms.lean`.)
-/

set_option autoImplicit false

namespace FPLean.Spikes.Integration

open FPLean.Spikes.SveTail

def pinned (base : Nat) (ws : List (BitVec 32)) : Bool :=
  ((List.range ws.length).zipWith (fun k (w : BitVec 32) =>
    s!" {String.ofList (Nat.toDigits 16 (base + 4 * k))}: {hex8 w}") ws).all
  (fun l => (rawSve128.splitOn l).length = 2)

#guard pinned 0x33dc500 entryWords
#guard pinned 0x33dc574 reloadWords
#guard pinned 0x33dc630 countWords
#guard pinned 0x33dc8d4 noTailWords
#guard pinned 0x33dc818 epiWords
#guard pinned 0x33dc6cc comb1Words
#guard (rawSve128.splitOn " 33dc63c: 54fff62a     \tb.ge\t0x33dc500 <").length = 2

end FPLean.Spikes.Integration
