import ProofLib
import Arm64.Trusted.Surface.IncludeBytes

/-!
# Code atom for `kernels/spike_sum_unroll2/sum_unroll2.o`

Same C function as `kernels/spike_sum/sum.c` with `#pragma clang loop unroll_count(2)`, same flags.
Bytes spliced from the committed object: `.text` at file offset `0x40`, 88 bytes; symbol `sum` is
`FUNC GLOBAL` at `.text+0`, size 88; no relocations (checked by `tests/spikes/check_atoms.sh`).

```
0x00: cbz  x1, 0x18            0x2c: add  x10, x0, x8, lsl #2   <- loop head
0x04: cmp  x1, #1              0x30: add  x8, x8, #2
0x08: b.ne 0x20                0x34: cmp  x9, x8
0x0c: movi d0, #0              0x38: ldp  s1, s2, [x10]
0x10: mov  x8, xzr             0x3c: fadd s0, s0, s1
0x14: b    0x4c                0x40: fadd s0, s0, s2
0x18: movi d0, #0              0x44: b.ne 0x2c
0x1c: ret                      0x48: tbz  w1, #0, 0x54
0x20: movi d0, #0              0x4c: ldr  s1, [x0, x8, lsl #2]  <- odd tail
0x24: mov  x8, xzr             0x50: fadd s0, s0, s1
0x28: and  x9, x1, #~1         0x54: ret
```
-/

set_option autoImplicit false
set_option maxRecDepth 20000

namespace FPLean.Spikes.SumUnroll2

open AtomSep.ObjLink

def sumUnroll2AtomId : AtomId := ⟨"spike_sum_unroll2", 0⟩

def sumUnroll2Atom : CodeAtom :=
  { id := sumUnroll2AtomId
    debugName := ".text (sum, unroll_count(2))"
    align := 4
    bytes := include_bytes% "../../../../kernels/spike_sum_unroll2/sum_unroll2.o" 0x40 88
    relocs := [] }

theorem sumUnroll2Atom_bytes :
    sumUnroll2Atom.bytes = [0xb40000c1#32, 0xf100043f#32, 0x540000c1#32, 0x2f00e400#32,
      0xaa1f03e8#32, 0x1400000e#32, 0x2f00e400#32, 0xd65f03c0#32, 0x2f00e400#32, 0xaa1f03e8#32,
      0x927ff829#32, 0x8b08080a#32, 0x91000908#32, 0xeb08013f#32, 0x2d400941#32, 0x1e212800#32,
      0x1e222800#32, 0x54ffff41#32, 0x36000061#32, 0xbc687801#32, 0x1e212800#32,
      0xd65f03c0#32].flatMap Arm64.leBytes32 := rfl

end FPLean.Spikes.SumUnroll2
