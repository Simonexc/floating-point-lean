import ProofLib
import Arm64.Trusted.Surface.IncludeBytes
import FPLean.Spikes.VSum.Spec

/-!
# Code atom for `kernels/spike_vsum/vsum.o`

Bytes spliced from the committed object: `.text` at file offset `0x40`, 224 bytes (56 words);
symbol `vsum` is `FUNC GLOBAL` at `.text+0`, size 224; no relocations (checked by
`tests/spikes/check_atoms.sh`). Disassembly: `kernels/spike_vsum/vsum.o.dis`.

Shape: `cmp x1,#4; b.hs` (n < 4 skips the vector loop); vector loop `0x20..0x38`
(`ldr q1,[x10],#16; add; add; cmp; fadd v0.4s,v0.4s,v1.4s @0x30; mov; b.ls`); lane fold
`0x3c..0x50` (`faddp s1,v0.2s; mov s2,v0.s[2]; subs; mov s0,v0.s[3]; fadd s1,s2,s1; fadd s0,s0,s1`);
an 8-way unrolled scalar tail `0x58..0xc0` (unreachable: at most 3 elements remain); scalar tail
loop `0xc4..0xd8`; `ret @0xdc`. The only word claimed by `FPLean.Trusted.decodeExt` is
`0x4e21d400` at `+0x30`.
-/

set_option autoImplicit false
set_option maxRecDepth 10000

namespace FPLean.Spikes.VSum

open AtomSep.ObjLink

def vsumAtomId : AtomId := ⟨"spike_vsum", 0⟩

def vsumAtom : CodeAtom :=
  { id := vsumAtomId
    debugName := ".text (vsum)"
    align := 4
    bytes := include_bytes% "../../../../kernels/spike_vsum/vsum.o" 0x40 224
    relocs := [] }

/-- The spliced object bytes are the trusted statement's `vsumCodeBytes`. -/
theorem vsumAtom_bytes : vsumAtom.bytes = vsumCodeBytes := rfl

end FPLean.Spikes.VSum
