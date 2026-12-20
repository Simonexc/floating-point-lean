fadd v0.4s, v1.4s, v2.4s
fadd v0.2s, v1.2s, v2.2s
fadd v0.2d, v1.2d, v2.2d
faddp v0.4s, v1.4s, v2.4s
faddp s0, v1.2s
faddp d0, v1.2d
fadd s0, s1, s2
fadd d0, d1, d2
mov s8, v0.s[1]
dup v0.4s, v1.s[0]
ld1 {v0.4s}, [x0]
ld1 {v0.4s, v1.4s}, [x0], #32
ldr q0, [x0, #16]
ldp q0, q1, [x0]
ldur q0, [x0, #-16]
str s0, [x1]
movi v0.4s, #0
movi v0.2s, #0
mov v0.16b, v1.16b
fadd z0.s, z1.s, z2.s
fadd z0.s, p0/m, z0.s, z1.s
faddv s0, p0, z1.s
fadda s2, p0, s2, z3.s
whilelo p0.s, xzr, x5
whilelo p0.s, x0, x5
ld1w {z3.s}, p0/z, [x6, x0, lsl #2]
ld1w {z3.s}, p0/z, [x6]
ld1w {z3.s}, p0/z, [x6, #1, mul vl]
ptrue p0.s
ptrue p0.b, vl32
lastb s1, p1, z1.s
insr z0.s, s4
ld1rw {z0.s}, p0/z, [x0]
mov z0.s, z1.s[4]
mov z0.d, z1.d
fmla v0.4s, v1.4s, v2.4s
