import ProofLib
import Arm64.Trusted.Surface.IncludeBytes

/-!
# Code atoms for the binary mutants of `kernels/spike_sum/sum.o` (`tests/mutation/`)

Each `tests/mutation/<m>.s` is the clang -O2 `sum` with one instruction changed (or inserted),
assembled by `tests/mutation/run.sh` (`clang --target=aarch64-linux-gnu -c`). `.text` is at file
offset `0x40` in every object (checked by the script with `llvm-readelf`).
-/

set_option autoImplicit false

namespace FPLean.Mutation

open AtomSep.ObjLink

/-- m1: `fadd s0, s0, s1` → `fsub s0, s0, s1`. -/
def m1Atom : CodeAtom :=
  { id := ⟨"mut_fsub", 0⟩, debugName := ".text (m1_fsub)", align := 4
    bytes := include_bytes% "../../../tests/mutation/m1_fsub.o" 0x40 28, relocs := [] }

theorem m1Atom_bytes :
    m1Atom.bytes = [0x2f00e400#32, 0xb40000a1#32, 0xbc404401#32, 0xf1000421#32,
      0x1e213800#32, 0x54ffffa1#32, 0xd65f03c0#32].flatMap Arm64.leBytes32 := rfl

/-- m2: extra `sub x1, x1, #1` before the loop (n - 1 iterations). -/
def m2Atom : CodeAtom :=
  { id := ⟨"mut_nminus1", 0⟩, debugName := ".text (m2_nminus1)", align := 4
    bytes := include_bytes% "../../../tests/mutation/m2_nminus1.o" 0x40 32, relocs := [] }

theorem m2Atom_bytes :
    m2Atom.bytes = [0x2f00e400#32, 0xd1000421#32, 0xb40000a1#32, 0xbc404401#32, 0xf1000421#32,
      0x1e212800#32, 0x54ffffa1#32, 0xd65f03c0#32].flatMap Arm64.leBytes32 := rfl

/-- m3: operands swapped, `fadd s0, s1, s0`. -/
def m3Atom : CodeAtom :=
  { id := ⟨"mut_swap", 0⟩, debugName := ".text (m3_swap)", align := 4
    bytes := include_bytes% "../../../tests/mutation/m3_swap.o" 0x40 28, relocs := [] }

theorem m3Atom_bytes :
    m3Atom.bytes = [0x2f00e400#32, 0xb40000a1#32, 0xbc404401#32, 0xf1000421#32,
      0x1e202820#32, 0x54ffffa1#32, 0xd65f03c0#32].flatMap Arm64.leBytes32 := rfl

/-- m4: wrong destination register, `fadd s1, s0, s1`. -/
def m4Atom : CodeAtom :=
  { id := ⟨"mut_wrongreg", 0⟩, debugName := ".text (m4_wrongreg)", align := 4
    bytes := include_bytes% "../../../tests/mutation/m4_wrongreg.o" 0x40 28, relocs := [] }

theorem m4Atom_bytes :
    m4Atom.bytes = [0x2f00e400#32, 0xb40000a1#32, 0xbc404401#32, 0xf1000421#32,
      0x1e212801#32, 0x54ffffa1#32, 0xd65f03c0#32].flatMap Arm64.leBytes32 := rfl

end FPLean.Mutation
