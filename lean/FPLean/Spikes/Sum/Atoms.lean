import ProofLib
import Arm64.Trusted.Surface.IncludeBytes

/-!
# Code atom for `kernels/spike_sum/sum.o`

Bytes spliced from the committed object: `.text` at file offset `0x40`, 28 bytes; symbol `sum`
is `FUNC GLOBAL` at `.text+0`, size 28; no relocations (checked by `tests/spikes/check_atoms.sh`).

```
0x00: 2f00e400  movi d0, #0
0x04: b40000a1  cbz  x1, 0x18
0x08: bc404401  ldr  s1, [x0], #4      <- loop head
0x0c: f1000421  subs x1, x1, #1
0x10: 1e212800  fadd s0, s0, s1
0x14: 54ffffa1  b.ne 0x08
0x18: d65f03c0  ret
```
-/

set_option autoImplicit false

namespace FPLean.Spikes.Sum

open AtomSep.ObjLink

def sumAtomId : AtomId := ⟨"spike_sum", 0⟩

def sumAtom : CodeAtom :=
  { id := sumAtomId
    debugName := ".text (sum)"
    align := 4
    bytes := include_bytes% "../../../../kernels/spike_sum/sum.o" 0x40 28
    relocs := [] }

theorem sumAtom_bytes :
    sumAtom.bytes = [0x2f00e400#32, 0xb40000a1#32, 0xbc404401#32, 0xf1000421#32,
      0x1e212800#32, 0x54ffffa1#32, 0xd65f03c0#32].flatMap Arm64.leBytes32 := rfl

end FPLean.Spikes.Sum
