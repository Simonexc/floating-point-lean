import ProofLib
import Arm64.Trusted.Surface.IncludeBytes

/-!
# Code atom for `kernels/spike_add/add.o`

The bytes are spliced at elaboration time from the committed object file: `.text` of `add.o`
starts at file offset `0x40` and is 8 bytes long, and the symbol `add` is `FUNC GLOBAL` at
`.text+0`, size 8, with no relocations (`llvm-readelf -S -s -r`, checked by
`tests/spikes/check_atoms.sh`). `addAtom_bytes` pins the decoded words so that a rebuilt
object with different code fails to elaborate.
-/

set_option autoImplicit false

namespace FPLean.Spikes.Add

open AtomSep.ObjLink

def addAtomId : AtomId := ⟨"spike_add", 0⟩

/-- `.text` of `add.o`: `fadd s0, s0, s1; ret`. -/
def addAtom : CodeAtom :=
  { id := addAtomId
    debugName := ".text (add)"
    align := 4
    bytes := include_bytes% "../../../../kernels/spike_add/add.o" 0x40 8
    relocs := [] }

theorem addAtom_bytes :
    addAtom.bytes = [0x00#8, 0x28#8, 0x21#8, 0x1e#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8] := rfl

end FPLean.Spikes.Add
