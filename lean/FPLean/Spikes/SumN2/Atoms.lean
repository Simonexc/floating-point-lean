import ProofLib
import Arm64.Trusted.Surface.IncludeBytes

/-!
# Code atom for `kernels/spike_sum_n2/sum_n2.o`

`kernels/spike_sum/sum.c` (unchanged source) compiled with the same flags plus
`-mcpu=neoverse-n2` (the ARM CI runner's core): clang then unrolls by 4 with `ldp` pairs and a
remainder loop. Bytes spliced from the committed object: `.text` at file offset `0x40`, 148 bytes;
symbol `sum` at `.text+0`, size 148; no `.text` relocations (`tests/spikes/check_atoms.sh`).

```
0x00: b4000101  cbz x1, 0x20 <sum+0x20>
0x04: 92400428  and x8, x1, #0x3
0x08: f100103f  cmp x1, #0x4
0x0c: 540000e2  b.hs 0x28 <sum+0x28>
0x10: aa1f03e9  mov x9, xzr
0x14: 2f00e400  movi d0, #0000000000000000
0x18: b50002a8  cbnz x8, 0x6c <sum+0x6c>
0x1c: d65f03c0  ret
0x20: 2f00e400  movi d0, #0000000000000000
0x24: d65f03c0  ret
0x28: 927ef42a  and x10, x1, #0xfffffffffffffffc
0x2c: 2f00e400  movi d0, #0000000000000000
0x30: aa1f03e9  mov x9, xzr
0x34: 9100200b  add x11, x0, #0x8
0x38: cb0a03ea  neg x10, x10
0x3c: d503201f  nop
0x40: 2d7f0961  ldp s1, s2, [x11, #-0x8]
0x44: d1001129  sub x9, x9, #0x4
0x48: eb09015f  cmp x10, x9
0x4c: 1e212800  fadd s0, s0, s1
0x50: 1e222800  fadd s0, s0, s2
0x54: 2cc20961  ldp s1, s2, [x11], #0x10
0x58: 1e212800  fadd s0, s0, s1
0x5c: 1e222800  fadd s0, s0, s2
0x60: 54ffff01  b.ne 0x40 <sum+0x40>
0x64: cb0903e9  neg x9, x9
0x68: b4fffda8  cbz x8, 0x1c <sum+0x1c>
0x6c: 8b090809  add x9, x0, x9, lsl #2
0x70: d503201f  nop
0x74: d503201f  nop
0x78: d503201f  nop
0x7c: d503201f  nop
0x80: bc404521  ldr s1, [x9], #0x4
0x84: f1000508  subs x8, x8, #0x1
0x88: 1e212800  fadd s0, s0, s1
0x8c: 54ffffa1  b.ne 0x80 <sum+0x80>
0x90: 17ffffe3  b 0x1c <sum+0x1c>
```
-/

set_option autoImplicit false
set_option maxRecDepth 20000

namespace FPLean.Spikes.SumN2

open AtomSep.ObjLink

def sumN2AtomId : AtomId := ⟨"spike_sum_n2", 0⟩

def sumN2Atom : CodeAtom :=
  { id := sumN2AtomId
    debugName := ".text (sum, -mcpu=neoverse-n2)"
    align := 4
    bytes := include_bytes% "../../../../kernels/spike_sum_n2/sum_n2.o" 0x40 148
    relocs := [] }

theorem sumN2Atom_bytes :
    sumN2Atom.bytes = [0xb4000101#32, 0x92400428#32, 0xf100103f#32, 0x540000e2#32, 0xaa1f03e9#32, 0x2f00e400#32,
      0xb50002a8#32, 0xd65f03c0#32, 0x2f00e400#32, 0xd65f03c0#32, 0x927ef42a#32, 0x2f00e400#32,
      0xaa1f03e9#32, 0x9100200b#32, 0xcb0a03ea#32, 0xd503201f#32, 0x2d7f0961#32, 0xd1001129#32,
      0xeb09015f#32, 0x1e212800#32, 0x1e222800#32, 0x2cc20961#32, 0x1e212800#32, 0x1e222800#32,
      0x54ffff01#32, 0xcb0903e9#32, 0xb4fffda8#32, 0x8b090809#32, 0xd503201f#32, 0xd503201f#32,
      0xd503201f#32, 0xd503201f#32, 0xbc404521#32, 0xf1000508#32, 0x1e212800#32, 0x54ffffa1#32,
      0x17ffffe3#32].flatMap Arm64.leBytes32 := rfl

end FPLean.Spikes.SumN2
