### vis_float_DEFAULT.raw.s: 354 instructions, 55 forms, 1 not supported: `fadd V.4s, V.4s, V.4s` (REJECTED)

| form | count | AlphaProof |
|---|---:|---|
| `fadd V.4s, V.4s, V.4s` | 72 | REJECTED |
| `add X, X, #imm` | 9 | supported |
| `add X, X, X` | 9 | supported |
| `add X, X, X, lsl #imm` | 6 | supported |
| `and X, X, #imm` | 1 | supported |
| `asr X, X, #imm` | 2 | supported |
| `b label` | 6 | supported |
| `b.ge label` | 1 | supported |
| `b.gt label` | 1 | supported |
| `b.le label` | 5 | supported |
| `b.lt label` | 1 | supported |
| `b.ne label` | 7 | supported |
| `clz X, X` | 1 | supported |
| `cmp W, #imm` | 1 | supported |
| `cmp X, #imm` | 3 | supported |
| `cmp X, X` | 9 | supported |
| `cmp X, X, lsl #imm` | 1 | supported |
| `csel X, X, X, lt` | 2 | supported |
| `fadd S, S, S` | 10 | supported |
| `ldp D, D, [SP, #imm]` | 4 | supported |
| `ldp Q, Q, [SP, #imm]` | 4 | supported |
| `ldp Q, Q, [X, #imm]` | 2 | supported |
| `ldp Q, Q, [X]` | 3 | supported |
| `ldp X, X, [SP, #imm]` | 1 | supported |
| `ldp X, X, [SP], #imm` | 1 | supported |
| `ldp X, X, [X]` | 1 | supported |
| `ldr S, [X]` | 1 | supported |
| `ldr S, [X], #imm` | 1 | supported |
| `ldur Q, [X, #imm]` | 8 | supported |
| `lsl W, W, W` | 1 | supported |
| `lsl X, X, #imm` | 4 | supported |
| `lsl X, X, X` | 2 | supported |
| `lsr X, X, #imm` | 1 | supported |
| `mov S, V.s[i]` | 6 | supported |
| `mov V.16b, V.16b` | 115 | supported |
| `mov W, #imm` | 3 | supported |
| `mov W, W` | 1 | supported |
| `mov X, #imm` | 7 | supported |
| `mov X, SP` | 1 | supported |
| `mov X, X` | 5 | supported |
| `movi V.2s, #imm` | 1 | supported |
| `movi V.4s, #imm` | 8 | supported |
| `nop` | 4 | supported |
| `ret` | 2 | supported |
| `sbfx X, X, #imm, #imm` | 1 | supported |
| `stp D, D, [SP, #imm]` | 4 | supported |
| `stp Q, Q, [SP, #imm]` | 4 | supported |
| `stp X, X, [SP, #imm]` | 1 | supported |
| `stp X, X, [SP, #imm]!` | 1 | supported |
| `str S, [X]` | 1 | supported |
| `sub W, W, W` | 1 | supported |
| `sub X, X, #imm` | 3 | supported |
| `sub X, X, X` | 1 | supported |
| `sxtw X, W` | 1 | supported |
| `tst X, X` | 2 | supported |

### vis_float_SVE128.raw.s: 369 instructions, 60 forms, 2 not supported: `fadd V.4s, V.4s, V.4s` (REJECTED), `fadda S, P, S, Z.s` (MISSING)

| form | count | AlphaProof |
|---|---:|---|
| `fadd V.4s, V.4s, V.4s` | 72 | REJECTED |
| `fadda S, P, S, Z.s` | 1 | MISSING |
| `add X, X, #imm` | 10 | supported |
| `add X, X, X` | 11 | supported |
| `add X, X, X, lsl #imm` | 4 | supported |
| `and X, X, #imm` | 1 | supported |
| `asr X, X, #imm` | 2 | supported |
| `b label` | 7 | supported |
| `b.ge label` | 1 | supported |
| `b.gt label` | 1 | supported |
| `b.le label` | 5 | supported |
| `b.lt label` | 1 | supported |
| `b.ne label` | 7 | supported |
| `clz X, X` | 1 | supported |
| `cmp W, #imm` | 1 | supported |
| `cmp X, #imm` | 3 | supported |
| `cmp X, X` | 9 | supported |
| `csel X, X, X, lt` | 2 | supported |
| `fadd S, S, S` | 9 | supported |
| `ld1w { Z.s }, P/z, [X, X, lsl #imm]` | 1 | supported |
| `ldp D, D, [SP, #imm]` | 4 | supported |
| `ldp Q, Q, [SP, #imm]` | 4 | supported |
| `ldp Q, Q, [X, #imm]` | 2 | supported |
| `ldp Q, Q, [X]` | 3 | supported |
| `ldp X, X, [SP, #imm]` | 1 | supported |
| `ldp X, X, [SP], #imm` | 1 | supported |
| `ldp X, X, [X]` | 1 | supported |
| `ldr S, [X]` | 1 | supported |
| `ldr X, [SP, #imm]` | 2 | supported |
| `ldur Q, [X, #imm]` | 8 | supported |
| `lsl W, W, W` | 1 | supported |
| `lsl X, X, #imm` | 6 | supported |
| `lsl X, X, X` | 2 | supported |
| `lsr X, X, #imm` | 1 | supported |
| `mov S, V.s[i]` | 6 | supported |
| `mov V.16b, V.16b` | 115 | supported |
| `mov W, #imm` | 3 | supported |
| `mov W, W` | 1 | supported |
| `mov X, #imm` | 8 | supported |
| `mov X, SP` | 1 | supported |
| `mov X, X` | 6 | supported |
| `movi V.2s, #imm` | 2 | supported |
| `movi V.4s, #imm` | 8 | supported |
| `neg X, X` | 1 | supported |
| `nop` | 5 | supported |
| `ret` | 2 | supported |
| `sbfx X, X, #imm, #imm` | 1 | supported |
| `stp D, D, [SP, #imm]` | 4 | supported |
| `stp Q, Q, [SP, #imm]` | 4 | supported |
| `stp X, X, [SP, #imm]` | 1 | supported |
| `stp X, X, [SP, #imm]!` | 1 | supported |
| `str S, [X]` | 1 | supported |
| `str X, [SP, #imm]` | 1 | supported |
| `sub W, W, W` | 1 | supported |
| `sub X, X, #imm` | 3 | supported |
| `sub X, X, X` | 3 | supported |
| `sxtw X, W` | 1 | supported |
| `tst X, X` | 2 | supported |
| `whilelo P.s, X, X` | 1 | supported |
| `whilelo P.s, XZR, X` | 1 | supported |

### cascade_sum_float_loop_DEFAULT.raw.s: 278 instructions, 47 forms, 0 not supported: none

| form | count | AlphaProof |
|---|---:|---|
| `add X, X, #imm` | 11 | supported |
| `add X, X, X` | 15 | supported |
| `add X, X, X, lsl #imm` | 1 | supported |
| `and X, X, #imm` | 4 | supported |
| `asr X, X, #imm` | 2 | supported |
| `b label` | 6 | supported |
| `b.eq label` | 3 | supported |
| `b.ge label` | 2 | supported |
| `b.gt label` | 4 | supported |
| `b.le label` | 6 | supported |
| `b.ne label` | 7 | supported |
| `bfi X, X, #imm, #imm` | 6 | supported |
| `bfxil X, X, #imm, #imm` | 6 | supported |
| `bl label` | 3 | supported |
| `cbnz X, label` | 1 | supported |
| `cbz X, label` | 1 | supported |
| `cmp X, #imm` | 13 | supported |
| `cmp X, X` | 11 | supported |
| `csel X, X, X, lt` | 2 | supported |
| `fadd S, S, S` | 15 | supported |
| `fmov D, X` | 12 | supported |
| `fmov W, S` | 12 | supported |
| `ldp X, X, [SP, #imm]` | 16 | supported |
| `ldp X, X, [SP], #imm` | 4 | supported |
| `ldp X, X, [X, #imm]` | 1 | supported |
| `ldp X, X, [X]` | 5 | supported |
| `ldr S, [X, X]` | 2 | supported |
| `ldr S, [X]` | 8 | supported |
| `ldr X, [SP, #imm]` | 1 | supported |
| `lsl X, X, #imm` | 6 | supported |
| `lsr W, W, #imm` | 2 | supported |
| `madd X, X, X, X` | 4 | supported |
| `mov X, #imm` | 12 | supported |
| `mov X, SP` | 1 | supported |
| `mov X, X` | 37 | supported |
| `mul X, X, X` | 2 | supported |
| `nop` | 2 | supported |
| `ret` | 2 | supported |
| `stp X, X, [SP, #imm]` | 9 | supported |
| `stp X, X, [SP, #imm]!` | 1 | supported |
| `stp X, X, [X]` | 1 | supported |
| `str S, [X, X]` | 2 | supported |
| `str S, [X]` | 5 | supported |
| `str X, [SP, #imm]` | 1 | supported |
| `sub X, X, #imm` | 1 | supported |
| `sxtw X, W` | 4 | supported |
| `ushr D, D, #imm` | 6 | supported |

### cascade_sum_float_loop_SVE128.raw.s: 278 instructions, 47 forms, 0 not supported: none

| form | count | AlphaProof |
|---|---:|---|
| `add X, X, #imm` | 11 | supported |
| `add X, X, X` | 15 | supported |
| `add X, X, X, lsl #imm` | 1 | supported |
| `and X, X, #imm` | 4 | supported |
| `asr X, X, #imm` | 2 | supported |
| `b label` | 6 | supported |
| `b.eq label` | 3 | supported |
| `b.ge label` | 2 | supported |
| `b.gt label` | 4 | supported |
| `b.le label` | 6 | supported |
| `b.ne label` | 7 | supported |
| `bfi X, X, #imm, #imm` | 6 | supported |
| `bfxil X, X, #imm, #imm` | 6 | supported |
| `bl label` | 3 | supported |
| `cbnz X, label` | 1 | supported |
| `cbz X, label` | 1 | supported |
| `cmp X, #imm` | 13 | supported |
| `cmp X, X` | 11 | supported |
| `csel X, X, X, lt` | 2 | supported |
| `fadd S, S, S` | 15 | supported |
| `fmov D, X` | 12 | supported |
| `fmov W, S` | 12 | supported |
| `ldp X, X, [SP, #imm]` | 16 | supported |
| `ldp X, X, [SP], #imm` | 4 | supported |
| `ldp X, X, [X, #imm]` | 1 | supported |
| `ldp X, X, [X]` | 5 | supported |
| `ldr S, [X, X]` | 2 | supported |
| `ldr S, [X]` | 8 | supported |
| `ldr X, [SP, #imm]` | 1 | supported |
| `lsl X, X, #imm` | 6 | supported |
| `lsr W, W, #imm` | 2 | supported |
| `madd X, X, X, X` | 4 | supported |
| `mov X, #imm` | 12 | supported |
| `mov X, SP` | 1 | supported |
| `mov X, X` | 37 | supported |
| `mul X, X, X` | 2 | supported |
| `nop` | 2 | supported |
| `ret` | 2 | supported |
| `stp X, X, [SP, #imm]` | 9 | supported |
| `stp X, X, [SP, #imm]!` | 1 | supported |
| `stp X, X, [X]` | 1 | supported |
| `str S, [X, X]` | 2 | supported |
| `str S, [X]` | 5 | supported |
| `str X, [SP, #imm]` | 1 | supported |
| `sub X, X, #imm` | 1 | supported |
| `sxtw X, W` | 4 | supported |
| `ushr D, D, #imm` | 6 | supported |

### cascade_sum_float_loop_SVE256.raw.s: 1478 instructions, 92 forms, 1 not supported: `fadda S, P, S, Z.s` (MISSING)

| form | count | AlphaProof |
|---|---:|---|
| `fadda S, P, S, Z.s` | 4 | MISSING |
| `add X, X, #imm` | 55 | supported |
| `add X, X, X` | 76 | supported |
| `add X, X, X, lsl #imm` | 10 | supported |
| `and X, X, #imm` | 18 | supported |
| `asr X, X, #imm` | 6 | supported |
| `b label` | 22 | supported |
| `b.eq label` | 3 | supported |
| `b.ge label` | 23 | supported |
| `b.gt label` | 3 | supported |
| `b.le label` | 22 | supported |
| `b.ls label` | 3 | supported |
| `b.lt label` | 4 | supported |
| `b.ne label` | 25 | supported |
| `bfi X, X, #imm, #imm` | 8 | supported |
| `bfxil X, X, #imm, #imm` | 8 | supported |
| `bl label` | 4 | supported |
| `cbnz X, label` | 1 | supported |
| `cbz X, label` | 4 | supported |
| `clz X, X` | 3 | supported |
| `cmp W, #imm` | 3 | supported |
| `cmp X, #imm` | 25 | supported |
| `cmp X, X` | 59 | supported |
| `csel W, W, W, ge` | 2 | supported |
| `csel X, X, X, ge` | 7 | supported |
| `csel X, X, X, ls` | 3 | supported |
| `csel X, X, X, lt` | 4 | supported |
| `csel X, X, XZR, gt` | 1 | supported |
| `csneg X, X, X, mi` | 3 | supported |
| `fadd S, S, S` | 87 | supported |
| `fadd Z.s, Z.s, Z.s` | 104 | supported |
| `fmov D, X` | 16 | supported |
| `fmov W, S` | 16 | supported |
| `insr Z.s, S` | 21 | supported |
| `lastb S, P, Z.s` | 6 | supported |
| `ld1rw { Z.s }, P/z, [X]` | 3 | supported |
| `ld1w { Z.s }, P/z, [X, #imm, mul vl]` | 12 | supported |
| `ld1w { Z.s }, P/z, [X, X, lsl #imm]` | 1 | supported |
| `ld1w { Z.s }, P/z, [X]` | 14 | supported |
| `ldp D, D, [SP, #imm]` | 2 | supported |
| `ldp X, X, [SP, #imm]` | 18 | supported |
| `ldp X, X, [SP], #imm` | 2 | supported |
| `ldp X, X, [X, #imm]` | 1 | supported |
| `ldp X, X, [X]` | 8 | supported |
| `ldr D, [SP, #imm]` | 3 | supported |
| `ldr S, [X, X, lsl #imm]` | 4 | supported |
| `ldr S, [X, X]` | 69 | supported |
| `ldr S, [X]` | 19 | supported |
| `ldr X, [SP, #imm]` | 52 | supported |
| `lsl W, W, W` | 3 | supported |
| `lsl X, X, #imm` | 35 | supported |
| `lsl X, X, X` | 6 | supported |
| `lsr W, W, #imm` | 3 | supported |
| `lsr X, X, #imm` | 4 | supported |
| `madd X, X, X, X` | 14 | supported |
| `mov P.b, P.b` | 1 | supported |
| `mov S, V.s[i]` | 18 | supported |
| `mov W, #imm` | 8 | supported |
| `mov W, W` | 2 | supported |
| `mov X, #imm` | 39 | supported |
| `mov X, SP` | 1 | supported |
| `mov X, X` | 78 | supported |
| `mov Z.d, Z.d` | 156 | supported |
| `mov Z.s, #imm` | 24 | supported |
| `mov Z.s, Z.s[i]` | 18 | supported |
| `movi V.2s, #imm` | 2 | supported |
| `mul X, X, X` | 19 | supported |
| `neg X, X` | 1 | supported |
| `neg X, X, lsl #imm` | 1 | supported |
| `negs X, X` | 3 | supported |
| `nop` | 3 | supported |
| `pfalse P.b` | 3 | supported |
| `ptrue P.b, vl32` | 6 | supported |
| `ret` | 2 | supported |
| `sbfx X, X, #imm, #imm` | 3 | supported |
| `stp D, D, [SP, #imm]` | 2 | supported |
| `stp X, X, [SP, #imm]` | 33 | supported |
| `stp X, X, [SP, #imm]!` | 1 | supported |
| `stp X, X, [X]` | 1 | supported |
| `str D, [SP, #imm]` | 2 | supported |
| `str S, [X, X, lsl #imm]` | 4 | supported |
| `str S, [X, X]` | 33 | supported |
| `str S, [X]` | 12 | supported |
| `str X, [SP, #imm]` | 23 | supported |
| `sub W, W, W` | 3 | supported |
| `sub X, X, #imm` | 12 | supported |
| `sub X, X, X` | 8 | supported |
| `sxtw X, W` | 8 | supported |
| `tst X, X` | 6 | supported |
| `ushr D, D, #imm` | 8 | supported |
| `whilelo P.s, X, X` | 1 | supported |
| `whilelo P.s, XZR, X` | 1 | supported |

### Extra forms (tools/wheel/probe_forms.s)

| instruction | AlphaProof |
|---|---|
| `dup v0.4s, v1.s[0]` | supported |
| `fadd d0, d1, d2` | supported |
| `fadd s0, s1, s2` | supported |
| `fadd v0.2d, v1.2d, v2.2d` | REJECTED: Exception: unsupported AdvSIMD: simdThreeSame vector-FP FADD (q=1 u=0 size=1 opcode=26) — vector FP not modeled in Arm64/Trusted/ISA |
| `fadd v0.2s, v1.2s, v2.2s` | REJECTED: Exception: unsupported AdvSIMD: simdThreeSame vector-FP FADD (q=0 u=0 size=0 opcode=26) — vector FP not modeled in Arm64/Trusted/ISA |
| `fadd v0.4s, v1.4s, v2.4s` | REJECTED: Exception: unsupported AdvSIMD: simdThreeSame vector-FP FADD (q=1 u=0 size=0 opcode=26) — vector FP not modeled in Arm64/Trusted/ISA |
| `fadd z0.s, p0/m, z0.s, z1.s` | supported |
| `fadd z0.s, z1.s, z2.s` | supported |
| `fadda s2, p0, s2, z3.s` | MISSING (decode = none) |
| `faddp d0, v1.2d` | supported |
| `faddp s0, v1.2s` | supported |
| `faddp v0.4s, v1.4s, v2.4s` | REJECTED: Exception: unsupported AdvSIMD: simdThreeSame vector-FP FADDP (q=1 u=1 size=0 opcode=26) — vector FP not modeled in Arm64/Trusted/ISA |
| `faddv s0, p0, z1.s` | supported |
| `fmla v0.4s, v1.4s, v2.4s` | REJECTED: Exception: unsupported AdvSIMD: simdThreeSame vector-FP FMLA (q=1 u=0 size=0 opcode=25) — vector FP not modeled in Arm64/Trusted/ISA |
| `insr z0.s, s4` | supported |
| `lastb s1, p1, z1.s` | supported |
| `ld1 { v0.4s }, [x0]` | supported |
| `ld1 { v0.4s, v1.4s }, [x0], #32` | supported |
| `ld1rw { z0.s }, p0/z, [x0]` | supported |
| `ld1w { z3.s }, p0/z, [x6, #0x1, mul vl]` | supported |
| `ld1w { z3.s }, p0/z, [x6, x0, lsl #2]` | supported |
| `ld1w { z3.s }, p0/z, [x6]` | supported |
| `ldp q0, q1, [x0]` | supported |
| `ldr q0, [x0, #0x10]` | supported |
| `ldur q0, [x0, #-0x10]` | supported |
| `mov s8, v0.s[1]` | supported |
| `mov v0.16b, v1.16b` | supported |
| `mov z0.d, z1.d` | supported |
| `mov z0.s, z1.s[4]` | supported |
| `movi v0.2s, #0x0` | supported |
| `movi v0.4s, #0x0` | supported |
| `ptrue p0.b, vl32` | supported |
| `ptrue p0.s` | supported |
| `str s0, [x1]` | supported |
| `whilelo p0.s, x0, x5` | supported |
| `whilelo p0.s, xzr, x5` | supported |
