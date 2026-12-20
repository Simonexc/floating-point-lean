00000000041a3b20 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll>:
 41a3b20:      	stp	x29, x30, [sp, #-0x130]!
 41a3b24:      	mov	x29, sp
 41a3b28:      	stp	x19, x20, [sp, #0x10]
 41a3b2c:      	mov	x20, x3
 41a3b30:      	ldp	x0, x19, [x2]
 41a3b34:      	stp	x21, x22, [sp, #0x20]
 41a3b38:      	stp	x23, x24, [sp, #0x30]
 41a3b3c:      	mov	x24, x1
 41a3b40:      	ldp	x21, x10, [x2, #0x10]
 41a3b44:      	cbz	x0, 0x41a3b68 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x48>
 41a3b48:      	cbnz	x21, 0x41a464c <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0xb2c>
 41a3b4c:      	mov	x2, x19
 41a3b50:      	mov	x1, x4
 41a3b54:      	mov	x19, x10
 41a3b58:      	mov	x4, x3
 41a3b5c:      	mov	x10, x2
 41a3b60:      	mov	x20, x1
 41a3b64:      	mov	x21, x0
 41a3b68:      	cmp	x19, #0x4
 41a3b6c:      	b.eq	0x41a3b9c <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x7c>
 41a3b70:      	cmp	x10, #0x4
 41a3b74:      	b.eq	0x41a5054 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x1534>
 41a3b78:      	cmp	x10, x19
 41a3b7c:      	b.le	0x41a46c0 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0xba0>
 41a3b80:      	cmp	x4, #0x0
 41a3b84:      	b.gt	0x41a4ab0 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0xf90>
 41a3b88:      	ldp	x19, x20, [sp, #0x10]
 41a3b8c:      	ldp	x21, x22, [sp, #0x20]
 41a3b90:      	ldp	x23, x24, [sp, #0x30]
 41a3b94:      	ldp	x29, x30, [sp], #0x130
 41a3b98:      	ret
 41a3b9c:      	cmp	x20, #0x7
 41a3ba0:      	b.gt	0x41a4d20 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x1200>
 41a3ba4:      	cmp	x10, #0x4
 41a3ba8:      	b.ne	0x41a3b78 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x58>
 41a3bac:      	stp	x25, x26, [sp, #0x40]
 41a3bb0:      	stp	x27, x28, [sp, #0x50]
 41a3bb4:      	cmp	x4, #0x7
 41a3bb8:      	b.le	0x41a46c8 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0xba8>
 41a3bbc:      	stp	d8, d9, [sp, #0x60]
 41a3bc0:      	cmp	x4, #0x1f
 41a3bc4:      	b.le	0x41a5100 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x15e0>
 41a3bc8:      	sub	x0, x20, #0x1
 41a3bcc:      	mov	w26, #0x40              // =64
 41a3bd0:      	clz	x0, x0
 41a3bd4:      	lsl	x12, x21, #1
 41a3bd8:      	ldp	x15, x1, [x24]
 41a3bdc:      	ptrue	p0.b, vl32
 41a3be0:      	sub	w26, w26, w0
 41a3be4:      	pfalse	p1.b
 41a3be8:      	mov	w0, #0x1                // =1
 41a3bec:      	add	x13, x12, x21
 41a3bf0:      	sbfx	x27, x26, #2, #30
 41a3bf4:      	lsl	x25, x21, #3
 41a3bf8:      	lsl	x9, x21, #2
 41a3bfc:      	add	x7, x21, x13, lsl #3
 41a3c00:      	lsl	w0, w0, w27
 41a3c04:      	lsl	x17, x21, #4
 41a3c08:      	sxtw	x30, w0
 41a3c0c:      	add	x8, x15, x25
 41a3c10:      	sub	x0, x30, #0x1
 41a3c14:      	mov	x28, x12
 41a3c18:      	sub	x16, x25, x21
 41a3c1c:      	add	x14, x9, x21
 41a3c20:      	sub	x17, x17, x21
 41a3c24:      	lsl	x23, x21, #5
 41a3c28:      	neg	x22, x21, lsl #1
 41a3c2c:      	add	x7, x15, x7
 41a3c30:      	add	x5, x8, x25
 41a3c34:      	mov	x6, x15
 41a3c38:      	mov	x10, x1
 41a3c3c:      	sub	x24, x21, x9
 41a3c40:      	stp	x0, x15, [sp, #0x88]
 41a3c44:      	mov	x0, x1
 41a3c48:      	mov	x18, #0x0               // =0
 41a3c4c:      	str	d10, [sp, #0x70]
 41a3c50:      	cmp	x20, #0x2
 41a3c54:      	b.le	0x41a501c <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x14fc>
 41a3c58:      	ldr	x1, [sp, #0x88]
 41a3c5c:      	cmp	w26, #0x14
 41a3c60:      	mov	x2, #0x10               // =16
 41a3c64:      	csel	x2, x30, x2, ge
 41a3c68:      	mov	x3, #0x4                // =4
 41a3c6c:      	mov	w15, #0x4               // =4
 41a3c70:      	mov	x11, #0xf               // =15
 41a3c74:      	csel	x3, x27, x3, ge
 41a3c78:      	csel	w15, w27, w15, ge
 41a3c7c:      	csel	x11, x1, x11, ge
 41a3c80:      	cmp	x2, x20
 41a3c84:      	b.gt	0x41a5128 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x1608>
 41a3c88:      	lsl	x3, x3, #1
 41a3c8c:      	lsl	x15, x11, x15
 41a3c90:      	mov	x1, #0x0                // =0
 41a3c94:      	str	x21, [sp, #0x80]
 41a3c98:      	lsl	x11, x11, x3
 41a3c9c:      	mov	x3, x2
 41a3ca0:      	mov	z21.s, #0x0             // =0
 41a3ca4:      	mov	z23.d, z21.d
 41a3ca8:      	mov	z24.d, z21.d
 41a3cac:      	mov	z22.d, z21.d
 41a3cb0:      	mov	z5.d, z21.d
 41a3cb4:      	mov	z19.d, z21.d
 41a3cb8:      	mov	z20.d, z21.d
 41a3cbc:      	mov	z16.d, z21.d
 41a3cc0:      	mov	z6.d, z21.d
 41a3cc4:      	mov	z17.d, z21.d
 41a3cc8:      	mov	z18.d, z21.d
 41a3ccc:      	mov	z7.d, z21.d
 41a3cd0:      	madd	x1, x1, x19, x10
 41a3cd4:      	mov	x21, #0x0               // =0
 41a3cd8:      	mov	z0.s, #0x0              // =0
 41a3cdc:      	mov	z3.d, z0.d
 41a3ce0:      	mov	z2.d, z0.d
 41a3ce4:      	mov	z1.d, z0.d
 41a3ce8:      	ld1w	{ z8.s }, p0/z, [x1]
 41a3cec:      	ld1w	{ z4.s }, p0/z, [x1, #0x1, mul vl]
 41a3cf0:      	add	x21, x21, #0x1
 41a3cf4:      	fadd	z1.s, z1.s, z8.s
 41a3cf8:      	fadd	z2.s, z2.s, z4.s
 41a3cfc:      	ld1w	{ z8.s }, p0/z, [x1, #0x2, mul vl]
 41a3d00:      	ld1w	{ z4.s }, p0/z, [x1, #0x3, mul vl]
 41a3d04:      	fadd	z3.s, z3.s, z8.s
 41a3d08:      	add	x1, x1, x19
 41a3d0c:      	fadd	z0.s, z0.s, z4.s
 41a3d10:      	cmp	x21, x2
 41a3d14:      	b.ne	0x41a3ce8 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x1c8>
 41a3d18:      	mov	x1, x3
 41a3d1c:      	fadd	z7.s, z7.s, z1.s
 41a3d20:      	fadd	z18.s, z18.s, z2.s
 41a3d24:      	fadd	z17.s, z17.s, z3.s
 41a3d28:      	fadd	z6.s, z6.s, z0.s
 41a3d2c:      	tst	x15, x3
 41a3d30:      	b.ne	0x41a3d7c <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x25c>
 41a3d34:      	fadd	z16.s, z16.s, z7.s
 41a3d38:      	fadd	z20.s, z20.s, z18.s
 41a3d3c:      	fadd	z19.s, z19.s, z17.s
 41a3d40:      	fadd	z5.s, z5.s, z6.s
 41a3d44:      	tst	x11, x3
 41a3d48:      	b.ne	0x41a5008 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x14e8>
 41a3d4c:      	fadd	z21.s, z21.s, z5.s
 41a3d50:      	fadd	z22.s, z22.s, z16.s
 41a3d54:      	mov	z5.s, #0x0              // =0
 41a3d58:      	fadd	z24.s, z24.s, z20.s
 41a3d5c:      	fadd	z23.s, z23.s, z19.s
 41a3d60:      	mov	z20.d, z5.d
 41a3d64:      	mov	z19.d, z5.d
 41a3d68:      	mov	z16.d, z5.d
 41a3d6c:      	mov	z6.d, z5.d
 41a3d70:      	mov	z17.d, z5.d
 41a3d74:      	mov	z18.d, z5.d
 41a3d78:      	mov	z7.d, z5.d
 41a3d7c:      	add	x3, x3, x2
 41a3d80:      	cmp	x3, x20
 41a3d84:      	b.le	0x41a3cd0 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x1b0>
 41a3d88:      	ldr	x21, [sp, #0x80]
 41a3d8c:      	cmp	x1, x20
 41a3d90:      	b.ge	0x41a5068 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x1548>
 41a3d94:      	madd	x2, x19, x1, x10
 41a3d98:      	mov	z0.s, #0x0              // =0
 41a3d9c:      	mov	z2.d, z0.d
 41a3da0:      	mov	z3.d, z0.d
 41a3da4:      	mov	z1.d, z0.d
 41a3da8:      	ld1w	{ z25.s }, p0/z, [x2]
 41a3dac:      	ld1w	{ z4.s }, p0/z, [x2, #0x1, mul vl]
 41a3db0:      	add	x1, x1, #0x1
 41a3db4:      	fadd	z1.s, z1.s, z25.s
 41a3db8:      	fadd	z3.s, z3.s, z4.s
 41a3dbc:      	ld1w	{ z25.s }, p0/z, [x2, #0x2, mul vl]
 41a3dc0:      	ld1w	{ z4.s }, p0/z, [x2, #0x3, mul vl]
 41a3dc4:      	fadd	z2.s, z2.s, z25.s
 41a3dc8:      	add	x2, x2, x19
 41a3dcc:      	fadd	z0.s, z0.s, z4.s
 41a3dd0:      	cmp	x1, x20
 41a3dd4:      	b.ne	0x41a3da8 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x288>
 41a3dd8:      	ldr	s8, [x6]
 41a3ddc:      	fadd	z1.s, z1.s, z7.s
 41a3de0:      	fadd	z1.s, z1.s, z16.s
 41a3de4:      	fadd	z1.s, z1.s, z22.s
 41a3de8:      	mov	s10, v1.s[1]
 41a3dec:      	fadd	z2.s, z2.s, z17.s
 41a3df0:      	fadd	s8, s8, s1
 41a3df4:      	fadd	z0.s, z0.s, z6.s
 41a3df8:      	mov	s27, v1.s[2]
 41a3dfc:      	fadd	z0.s, z0.s, z5.s
 41a3e00:      	mov	s7, v1.s[3]
 41a3e04:      	mov	z26.s, z1.s[4]
 41a3e08:      	mov	z4.s, z1.s[5]
 41a3e0c:      	mov	z25.s, z1.s[6]
 41a3e10:      	str	s8, [x6]
 41a3e14:      	lastb	s1, p1, z1.s
 41a3e18:      	ldr	s9, [x6, x21]
 41a3e1c:      	fadd	z3.s, z3.s, z18.s
 41a3e20:      	fadd	z3.s, z3.s, z20.s
 41a3e24:      	fadd	z3.s, z3.s, z24.s
 41a3e28:      	mov	s29, v3.s[1]
 41a3e2c:      	mov	z22.s, z3.s[4]
 41a3e30:      	fadd	s9, s9, s10
 41a3e34:      	mov	z20.s, z3.s[5]
 41a3e38:      	mov	s28, v3.s[2]
 41a3e3c:      	mov	z18.s, z3.s[6]
 41a3e40:      	mov	s24, v3.s[3]
 41a3e44:      	lastb	s16, p1, z3.s
 41a3e48:      	fadd	z2.s, z2.s, z19.s
 41a3e4c:      	fadd	z2.s, z2.s, z23.s
 41a3e50:      	str	s9, [x6, x21]
 41a3e54:      	mov	z23.s, z2.s[4]
 41a3e58:      	ldr	s17, [x6, x12]
 41a3e5c:      	mov	z9.s, z2.s[5]
 41a3e60:      	mov	s8, v2.s[1]
 41a3e64:      	mov	z10.s, z2.s[6]
 41a3e68:      	mov	s31, v2.s[2]
 41a3e6c:      	fadd	z0.s, z0.s, z21.s
 41a3e70:      	fadd	s5, s17, s27
 41a3e74:      	lastb	s27, p1, z2.s
 41a3e78:      	mov	s30, v2.s[3]
 41a3e7c:      	mov	z6.s, z0.s[5]
 41a3e80:      	mov	s21, v0.s[1]
 41a3e84:      	add	x1, x18, #0x3f
 41a3e88:      	mov	s19, v0.s[2]
 41a3e8c:      	add	x10, x10, #0x80
 41a3e90:      	str	s5, [x6, x12]
 41a3e94:      	add	x18, x18, #0x20
 41a3e98:      	mov	s17, v0.s[3]
 41a3e9c:      	ldr	s5, [x6, x13]
 41a3ea0:      	fadd	s5, s5, s7
 41a3ea4:      	mov	z7.s, z0.s[4]
 41a3ea8:      	str	s5, [x6, x13]
 41a3eac:      	ldr	s5, [x6, x21, lsl #2]
 41a3eb0:      	fadd	s26, s5, s26
 41a3eb4:      	mov	z5.s, z0.s[6]
 41a3eb8:      	str	s26, [x6, x21, lsl #2]
 41a3ebc:      	ldr	s26, [x6, x14]
 41a3ec0:      	fadd	s26, s26, s4
 41a3ec4:      	lastb	s4, p1, z0.s
 41a3ec8:      	str	s26, [x6, x14]
 41a3ecc:      	ldr	s26, [x8, x22]
 41a3ed0:      	fadd	s25, s26, s25
 41a3ed4:      	str	s25, [x8, x22]
 41a3ed8:      	ldr	s25, [x6, x16]
 41a3edc:      	fadd	s1, s25, s1
 41a3ee0:      	str	s1, [x6, x16]
 41a3ee4:      	ldr	s1, [x8]
 41a3ee8:      	fadd	s1, s1, s3
 41a3eec:      	str	s1, [x8]
 41a3ef0:      	ldr	s1, [x8, x21]
 41a3ef4:      	fadd	s1, s1, s29
 41a3ef8:      	str	s1, [x8, x21]
 41a3efc:      	ldr	s1, [x8, x12]
 41a3f00:      	fadd	s1, s1, s28
 41a3f04:      	str	s1, [x8, x12]
 41a3f08:      	ldr	s1, [x8, x13]
 41a3f0c:      	fadd	s1, s1, s24
 41a3f10:      	str	s1, [x8, x13]
 41a3f14:      	ldr	s1, [x8, x21, lsl #2]
 41a3f18:      	fadd	s1, s1, s22
 41a3f1c:      	str	s1, [x8, x21, lsl #2]
 41a3f20:      	add	x8, x8, x23
 41a3f24:      	ldr	s1, [x5, x24]
 41a3f28:      	fadd	s1, s1, s20
 41a3f2c:      	str	s1, [x5, x24]
 41a3f30:      	ldr	s1, [x5, x22]
 41a3f34:      	fadd	s1, s1, s18
 41a3f38:      	str	s1, [x5, x22]
 41a3f3c:      	ldr	s1, [x6, x17]
 41a3f40:      	fadd	s1, s1, s16
 41a3f44:      	str	s1, [x6, x17]
 41a3f48:      	add	x6, x6, x23
 41a3f4c:      	ldr	s1, [x5]
 41a3f50:      	fadd	s1, s1, s2
 41a3f54:      	str	s1, [x5]
 41a3f58:      	ldr	s1, [x5, x21]
 41a3f5c:      	fadd	s1, s1, s8
 41a3f60:      	str	s1, [x5, x21]
 41a3f64:      	ldr	s1, [x5, x12]
 41a3f68:      	fadd	s1, s1, s31
 41a3f6c:      	str	s1, [x5, x12]
 41a3f70:      	ldr	s1, [x5, x13]
 41a3f74:      	fadd	s1, s1, s30
 41a3f78:      	str	s1, [x5, x13]
 41a3f7c:      	ldr	s1, [x5, x21, lsl #2]
 41a3f80:      	fadd	s1, s1, s23
 41a3f84:      	str	s1, [x5, x21, lsl #2]
 41a3f88:      	ldr	s1, [x5, x14]
 41a3f8c:      	fadd	s1, s1, s9
 41a3f90:      	str	s1, [x5, x14]
 41a3f94:      	ldr	s1, [x7, x24]
 41a3f98:      	fadd	s1, s1, s10
 41a3f9c:      	str	s1, [x7, x24]
 41a3fa0:      	ldr	s1, [x5, x16]
 41a3fa4:      	fadd	s1, s1, s27
 41a3fa8:      	str	s1, [x5, x16]
 41a3fac:      	ldr	s1, [x5, x25]
 41a3fb0:      	fadd	s0, s1, s0
 41a3fb4:      	str	s0, [x5, x25]
 41a3fb8:      	ldr	s0, [x7]
 41a3fbc:      	fadd	s0, s0, s21
 41a3fc0:      	str	s0, [x7]
 41a3fc4:      	ldr	s0, [x7, x21]
 41a3fc8:      	fadd	s0, s0, s19
 41a3fcc:      	str	s0, [x7, x21]
 41a3fd0:      	ldr	s0, [x7, x12]
 41a3fd4:      	fadd	s0, s0, s17
 41a3fd8:      	str	s0, [x7, x12]
 41a3fdc:      	ldr	s0, [x7, x13]
 41a3fe0:      	fadd	s0, s0, s7
 41a3fe4:      	str	s0, [x7, x13]
 41a3fe8:      	ldr	s0, [x7, x21, lsl #2]
 41a3fec:      	fadd	s0, s0, s6
 41a3ff0:      	str	s0, [x7, x21, lsl #2]
 41a3ff4:      	ldr	s0, [x7, x14]
 41a3ff8:      	fadd	s0, s0, s5
 41a3ffc:      	str	s0, [x7, x14]
 41a4000:      	add	x7, x7, x23
 41a4004:      	ldr	s0, [x5, x17]
 41a4008:      	fadd	s0, s0, s4
 41a400c:      	str	s0, [x5, x17]
 41a4010:      	add	x5, x5, x23
 41a4014:      	cmp	x1, x4
 41a4018:      	b.lt	0x41a3c50 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x130>
 41a401c:      	mov	x1, x0
 41a4020:      	sub	x0, x4, #0x20
 41a4024:      	ldr	x15, [sp, #0x90]
 41a4028:      	lsr	x0, x0, #5
 41a402c:      	add	x2, x0, #0x1
 41a4030:      	lsl	x0, x0, #5
 41a4034:      	add	x0, x0, #0x27
 41a4038:      	lsl	x2, x2, #5
 41a403c:      	cmp	x0, x4
 41a4040:      	b.ge	0x41a507c <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x155c>
 41a4044:      	add	x0, x12, x21
 41a4048:      	ldr	d10, [sp, #0x70]
 41a404c:      	mov	x23, x9
 41a4050:      	lsl	x0, x0, #1
 41a4054:      	cmp	x20, #0x0
 41a4058:      	add	x10, x20, #0x3
 41a405c:      	csel	x10, x10, x20, lt
 41a4060:      	mov	w22, #0x40              // =64
 41a4064:      	mov	w5, #0x1                // =1
 41a4068:      	lsl	x7, x19, #1
 41a406c:      	asr	x10, x10, #2
 41a4070:      	add	x8, x7, x19
 41a4074:      	sub	x3, x10, #0x1
 41a4078:      	lsl	x6, x19, #2
 41a407c:      	clz	x3, x3
 41a4080:      	lsl	x27, x10, #2
 41a4084:      	sub	w22, w22, w3
 41a4088:      	mul	x9, x10, x19
 41a408c:      	madd	x3, x21, x2, x15
 41a4090:      	add	x12, x1, x2, lsl #2
 41a4094:      	sbfx	x26, x22, #2, #30
 41a4098:      	mov	x24, x2
 41a409c:      	lsl	x9, x9, #2
 41a40a0:      	ptrue	p0.b, vl32
 41a40a4:      	lsl	w5, w5, w26
 41a40a8:      	pfalse	p1.b
 41a40ac:      	sxtw	x30, w5
 41a40b0:      	sub	x5, x30, #0x1
 41a40b4:      	stp	x9, x5, [sp, #0x80]
 41a40b8:      	mov	x5, x15
 41a40bc:      	cmp	x20, #0xb
 41a40c0:      	b.le	0x41a5098 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x1578>
 41a40c4:      	ldr	x9, [sp, #0x88]
 41a40c8:      	cmp	w22, #0x14
 41a40cc:      	mov	x15, #0x10              // =16
 41a40d0:      	csel	x15, x30, x15, ge
 41a40d4:      	mov	x11, #0x4               // =4
 41a40d8:      	mov	w18, #0x4               // =4
 41a40dc:      	mov	x17, #0xf               // =15
 41a40e0:      	csel	x11, x26, x11, ge
 41a40e4:      	csel	w18, w26, w18, ge
 41a40e8:      	csel	x17, x9, x17, ge
 41a40ec:      	cmp	x10, x15
 41a40f0:      	b.lt	0x41a5160 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x1640>
 41a40f4:      	lsl	x11, x11, #1
 41a40f8:      	mov	x9, x15
 41a40fc:      	lsl	x18, x17, x18
 41a4100:      	stp	x21, x3, [sp, #0x90]
 41a4104:      	lsl	x17, x17, x11
 41a4108:      	mov	z7.s, #0x0              // =0
 41a410c:      	mov	x11, #0x0               // =0
 41a4110:      	str	x27, [sp, #0xa0]
 41a4114:      	mov	z22.d, z7.d
 41a4118:      	mov	z24.d, z7.d
 41a411c:      	mov	z23.d, z7.d
 41a4120:      	mov	z5.d, z7.d
 41a4124:      	mov	z20.d, z7.d
 41a4128:      	mov	z19.d, z7.d
 41a412c:      	mov	z21.d, z7.d
 41a4130:      	mov	z6.d, z7.d
 41a4134:      	mov	z16.d, z7.d
 41a4138:      	mov	z18.d, z7.d
 41a413c:      	mov	z17.d, z7.d
 41a4140:      	madd	x3, x6, x11, x12
 41a4144:      	mov	x21, x11
 41a4148:      	mov	z0.s, #0x0              // =0
 41a414c:      	mov	z3.d, z0.d
 41a4150:      	mov	z2.d, z0.d
 41a4154:      	mov	z1.d, z0.d
 41a4158:      	add	x27, x3, x19
 41a415c:      	ld1w	{ z4.s }, p0/z, [x27]
 41a4160:      	add	x21, x21, #0x1
 41a4164:      	add	x27, x3, x7
 41a4168:      	fadd	z2.s, z2.s, z4.s
 41a416c:      	ld1w	{ z4.s }, p0/z, [x27]
 41a4170:      	ld1w	{ z8.s }, p0/z, [x3]
 41a4174:      	add	x27, x3, x8
 41a4178:      	fadd	z3.s, z3.s, z4.s
 41a417c:      	add	x3, x3, x6
 41a4180:      	ld1w	{ z4.s }, p0/z, [x27]
 41a4184:      	fadd	z1.s, z1.s, z8.s
 41a4188:      	fadd	z0.s, z0.s, z4.s
 41a418c:      	cmp	x9, x21
 41a4190:      	b.ne	0x41a4158 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x638>
 41a4194:      	add	x11, x11, x15
 41a4198:      	fadd	z17.s, z17.s, z1.s
 41a419c:      	fadd	z18.s, z18.s, z2.s
 41a41a0:      	fadd	z16.s, z16.s, z3.s
 41a41a4:      	fadd	z6.s, z6.s, z0.s
 41a41a8:      	tst	x18, x11
 41a41ac:      	b.ne	0x41a41f8 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x6d8>
 41a41b0:      	fadd	z21.s, z21.s, z17.s
 41a41b4:      	fadd	z19.s, z19.s, z18.s
 41a41b8:      	fadd	z20.s, z20.s, z16.s
 41a41bc:      	fadd	z5.s, z5.s, z6.s
 41a41c0:      	tst	x17, x11
 41a41c4:      	b.ne	0x41a5084 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x1564>
 41a41c8:      	fadd	z7.s, z7.s, z5.s
 41a41cc:      	fadd	z23.s, z23.s, z21.s
 41a41d0:      	mov	z5.s, #0x0              // =0
 41a41d4:      	fadd	z24.s, z24.s, z19.s
 41a41d8:      	fadd	z22.s, z22.s, z20.s
 41a41dc:      	mov	z19.d, z5.d
 41a41e0:      	mov	z20.d, z5.d
 41a41e4:      	mov	z21.d, z5.d
 41a41e8:      	mov	z6.d, z5.d
 41a41ec:      	mov	z16.d, z5.d
 41a41f0:      	mov	z18.d, z5.d
 41a41f4:      	mov	z17.d, z5.d
 41a41f8:      	add	x9, x9, x15
 41a41fc:      	cmp	x9, x10
 41a4200:      	b.le	0x41a4140 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x620>
 41a4204:      	ldp	x21, x3, [sp, #0x90]
 41a4208:      	ldr	x27, [sp, #0xa0]
 41a420c:      	cmp	x10, x11
 41a4210:      	b.le	0x41a50ec <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x15cc>
 41a4214:      	madd	x9, x6, x11, x12
 41a4218:      	mov	z1.s, #0x0              // =0
 41a421c:      	mov	z2.d, z1.d
 41a4220:      	mov	z3.d, z1.d
 41a4224:      	mov	z0.d, z1.d
 41a4228:      	add	x15, x9, x19
 41a422c:      	ld1w	{ z4.s }, p0/z, [x15]
 41a4230:      	add	x11, x11, #0x1
 41a4234:      	add	x15, x9, x7
 41a4238:      	fadd	z3.s, z3.s, z4.s
 41a423c:      	ld1w	{ z4.s }, p0/z, [x15]
 41a4240:      	ld1w	{ z25.s }, p0/z, [x9]
 41a4244:      	add	x15, x9, x8
 41a4248:      	fadd	z2.s, z2.s, z4.s
 41a424c:      	add	x9, x9, x6
 41a4250:      	ld1w	{ z4.s }, p0/z, [x15]
 41a4254:      	fadd	z0.s, z0.s, z25.s
 41a4258:      	fadd	z1.s, z1.s, z4.s
 41a425c:      	cmp	x10, x11
 41a4260:      	b.ne	0x41a4228 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x708>
 41a4264:      	fadd	z0.s, z0.s, z17.s
 41a4268:      	fadd	z3.s, z3.s, z18.s
 41a426c:      	fadd	z0.s, z0.s, z21.s
 41a4270:      	fadd	z3.s, z3.s, z19.s
 41a4274:      	fadd	z2.s, z2.s, z16.s
 41a4278:      	fadd	z1.s, z1.s, z6.s
 41a427c:      	fadd	z2.s, z2.s, z20.s
 41a4280:      	fadd	z1.s, z1.s, z5.s
 41a4284:      	fadd	z0.s, z0.s, z23.s
 41a4288:      	fadd	z3.s, z3.s, z24.s
 41a428c:      	fadd	z2.s, z2.s, z22.s
 41a4290:      	fadd	z1.s, z1.s, z7.s
 41a4294:      	cmp	x27, x20
 41a4298:      	b.ge	0x41a42c0 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x7a0>
 41a429c:      	ldr	x9, [sp, #0x80]
 41a42a0:      	add	x11, x9, x12
 41a42a4:      	mov	x9, x27
 41a42a8:      	add	x9, x9, #0x1
 41a42ac:      	ld1w	{ z4.s }, p0/z, [x11]
 41a42b0:      	add	x11, x11, x19
 41a42b4:      	fadd	z0.s, z0.s, z4.s
 41a42b8:      	cmp	x9, x20
 41a42bc:      	b.ne	0x41a42a8 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x788>
 41a42c0:      	ldr	s4, [x3]
 41a42c4:      	fadd	z0.s, z0.s, z3.s
 41a42c8:      	fadd	z0.s, z0.s, z2.s
 41a42cc:      	fadd	z0.s, z0.s, z1.s
 41a42d0:      	mov	s7, v0.s[1]
 41a42d4:      	mov	z3.s, z0.s[5]
 41a42d8:      	fadd	s1, s4, s0
 41a42dc:      	mov	z4.s, z0.s[4]
 41a42e0:      	mov	s6, v0.s[2]
 41a42e4:      	mov	z2.s, z0.s[6]
 41a42e8:      	mov	s5, v0.s[3]
 41a42ec:      	lastb	s0, p1, z0.s
 41a42f0:      	add	x9, x24, #0xf
 41a42f4:      	add	x12, x12, #0x20
 41a42f8:      	str	s1, [x3]
 41a42fc:      	add	x24, x24, #0x8
 41a4300:      	ldr	s1, [x3, x21]
 41a4304:      	fadd	s1, s1, s7
 41a4308:      	str	s1, [x3, x21]
 41a430c:      	ldr	s1, [x3, x28]
 41a4310:      	fadd	s1, s1, s6
 41a4314:      	str	s1, [x3, x28]
 41a4318:      	ldr	s1, [x3, x13]
 41a431c:      	fadd	s1, s1, s5
 41a4320:      	str	s1, [x3, x13]
 41a4324:      	ldr	s1, [x3, x23]
 41a4328:      	fadd	s1, s1, s4
 41a432c:      	str	s1, [x3, x23]
 41a4330:      	ldr	s1, [x3, x14]
 41a4334:      	fadd	s1, s1, s3
 41a4338:      	str	s1, [x3, x14]
 41a433c:      	ldr	s1, [x3, x0]
 41a4340:      	fadd	s1, s1, s2
 41a4344:      	str	s1, [x3, x0]
 41a4348:      	ldr	s1, [x3, x16]
 41a434c:      	fadd	s0, s1, s0
 41a4350:      	str	s0, [x3, x16]
 41a4354:      	add	x3, x3, x25
 41a4358:      	cmp	x9, x4
 41a435c:      	b.lt	0x41a40bc <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x59c>
 41a4360:      	sub	x0, x4, #0x8
 41a4364:      	add	x3, x2, #0x7
 41a4368:      	sub	x0, x0, x2
 41a436c:      	cmp	x4, x3
 41a4370:      	and	x0, x0, #0xfffffffffffffff8
 41a4374:      	add	x2, x2, #0x8
 41a4378:      	csel	x0, x0, xzr, gt
 41a437c:      	mov	x15, x5
 41a4380:      	add	x2, x0, x2
 41a4384:      	cmp	x2, x4
 41a4388:      	b.ge	0x41a463c <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0xb1c>
 41a438c:      	cmp	x20, #0x0
 41a4390:      	add	x3, x20, #0x3
 41a4394:      	csel	x3, x3, x20, lt
 41a4398:      	negs	x6, x20
 41a439c:      	and	x0, x20, #0x3
 41a43a0:      	and	x6, x6, #0x3
 41a43a4:      	csneg	x6, x0, x6, mi
 41a43a8:      	and	x10, x3, #0xfffffffffffffffc
 41a43ac:      	sub	x11, x6, #0x1
 41a43b0:      	and	x27, x6, #0xfffffffffffffff8
 41a43b4:      	add	x27, x27, x10
 41a43b8:      	asr	x3, x3, #2
 41a43bc:      	cmp	x11, #0x6
 41a43c0:      	add	x4, x1, x4, lsl #2
 41a43c4:      	csel	x27, x10, x27, ls
 41a43c8:      	stp	x4, x21, [sp, #0x88]
 41a43cc:      	add	x0, x27, #0x5
 41a43d0:      	add	x5, x27, #0x6
 41a43d4:      	madd	x9, x3, x19, x2
 41a43d8:      	add	x13, x27, #0x3
 41a43dc:      	stp	x0, x5, [sp, #0xf0]
 41a43e0:      	mul	x0, x0, x19
 41a43e4:      	add	x12, x27, #0x2
 41a43e8:      	add	x30, x27, #0x4
 41a43ec:      	add	x23, x1, x9, lsl #2
 41a43f0:      	str	x0, [sp, #0xe8]
 41a43f4:      	add	x0, x1, x2, lsl #2
 41a43f8:      	mul	x1, x5, x19
 41a43fc:      	mul	x4, x13, x19
 41a4400:      	str	x1, [sp, #0x110]
 41a4404:      	mul	x1, x27, x19
 41a4408:      	lsl	x25, x19, #1
 41a440c:      	lsl	x22, x19, #3
 41a4410:      	lsr	x26, x6, #3
 41a4414:      	str	x1, [sp, #0xb0]
 41a4418:      	and	x1, x6, #0x7
 41a441c:      	str	x4, [sp, #0xd8]
 41a4420:      	add	x4, x27, #0x1
 41a4424:      	madd	x27, x27, x19, x19
 41a4428:      	add	x24, x25, x19
 41a442c:      	mul	x7, x12, x19
 41a4430:      	str	x4, [sp, #0xb8]
 41a4434:      	madd	x28, x21, x2, x15
 41a4438:      	mov	x21, x22
 41a443c:      	mul	x4, x30, x19
 41a4440:      	mov	x22, x19
 41a4444:      	str	x1, [sp, #0xc0]
 41a4448:      	lsl	x1, x19, #2
 41a444c:      	mov	x19, x25
 41a4450:      	mov	x25, x0
 41a4454:      	mov	x0, x26
 41a4458:      	mov	x26, x23
 41a445c:      	mov	x23, x0
 41a4460:      	stp	x3, x10, [sp, #0x98]
 41a4464:      	mov	x10, x20
 41a4468:      	mov	x20, x24
 41a446c:      	mov	x24, x27
 41a4470:      	mov	x27, x1
 41a4474:      	str	x11, [sp, #0xa8]
 41a4478:      	stp	x12, x7, [sp, #0xc8]
 41a447c:      	str	x4, [sp, #0xe0]
 41a4480:      	stp	x13, x30, [sp, #0x100]
 41a4484:      	mov	x0, x25
 41a4488:      	ldr	x3, [sp, #0x98]
 41a448c:      	mov	x2, x22
 41a4490:      	mov	x1, x27
 41a4494:      	str	x10, [sp, #0x80]
 41a4498:      	bl	0x4178580 <_ZN2at6native12_GLOBAL__N_113multi_row_sumIfLl4ENS1_14CastLoadPolicyIffEEEESt5arrayIT_XT0_EEPKclll>
 41a449c:      	fmov	w3, s0
 41a44a0:      	fmov	w4, s1
 41a44a4:      	mov	x16, #0x0               // =0
 41a44a8:      	fmov	w5, s2
 41a44ac:      	mov	x15, #0x0               // =0
 41a44b0:      	ldr	x10, [sp, #0x80]
 41a44b4:      	bfxil	x16, x3, #0, #32
 41a44b8:      	fmov	w3, s3
 41a44bc:      	bfi	x16, x4, #32, #32
 41a44c0:      	bfxil	x15, x5, #0, #32
 41a44c4:      	lsr	w0, w16, #0
 41a44c8:      	fmov	d1, x0
 41a44cc:      	ldr	x0, [sp, #0xa0]
 41a44d0:      	bfi	x15, x3, #32, #32
 41a44d4:      	cmp	x0, x10
 41a44d8:      	b.ge	0x41a45f0 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0xad0>
 41a44dc:      	ldr	x0, [sp, #0xa8]
 41a44e0:      	cmp	x0, #0x6
 41a44e4:      	b.ls	0x41a4558 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0xa38>
 41a44e8:      	add	x4, x26, x27
 41a44ec:      	mov	x3, x26
 41a44f0:      	mov	x5, #0x0                // =0
 41a44f4:      	ptrue	p0.b, vl32
 41a44f8:      	ldr	s4, [x4, x19]
 41a44fc:      	add	x5, x5, #0x1
 41a4500:      	ldr	s3, [x4, x22]
 41a4504:      	add	x0, x4, x20
 41a4508:      	ldr	s2, [x4]
 41a450c:      	ld1rw	{ z0.s }, p0/z, [x0]
 41a4510:      	ldr	s5, [x3, x20]
 41a4514:      	insr	z0.s, s4
 41a4518:      	ldr	s4, [x3, x19]
 41a451c:      	insr	z0.s, s3
 41a4520:      	ldr	s3, [x3, x22]
 41a4524:      	insr	z0.s, s2
 41a4528:      	ldr	s2, [x3]
 41a452c:      	insr	z0.s, s5
 41a4530:      	add	x4, x4, x21
 41a4534:      	insr	z0.s, s4
 41a4538:      	add	x3, x3, x21
 41a453c:      	insr	z0.s, s3
 41a4540:      	insr	z0.s, s2
 41a4544:      	fadda	s1, p0, s1, z0.s
 41a4548:      	cmp	x5, x23
 41a454c:      	b.ne	0x41a44f8 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x9d8>
 41a4550:      	ldr	x0, [sp, #0xc0]
 41a4554:      	cbz	x0, 0x41a45f0 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0xad0>
 41a4558:      	ldr	x0, [sp, #0xb0]
 41a455c:      	ldr	s0, [x25, x0]
 41a4560:      	ldr	x0, [sp, #0xb8]
 41a4564:      	fadd	s1, s1, s0
 41a4568:      	cmp	x0, x10
 41a456c:      	b.ge	0x41a45f0 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0xad0>
 41a4570:      	ldr	s0, [x25, x24]
 41a4574:      	ldr	x0, [sp, #0xc8]
 41a4578:      	fadd	s1, s1, s0
 41a457c:      	cmp	x0, x10
 41a4580:      	b.ge	0x41a45f0 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0xad0>
 41a4584:      	ldr	x0, [sp, #0xd0]
 41a4588:      	ldr	s0, [x25, x0]
 41a458c:      	ldr	x0, [sp, #0x100]
 41a4590:      	fadd	s1, s1, s0
 41a4594:      	cmp	x10, x0
 41a4598:      	b.le	0x41a45f0 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0xad0>
 41a459c:      	ldr	x0, [sp, #0xd8]
 41a45a0:      	ldr	s0, [x25, x0]
 41a45a4:      	ldr	x0, [sp, #0x108]
 41a45a8:      	fadd	s1, s1, s0
 41a45ac:      	cmp	x10, x0
 41a45b0:      	b.le	0x41a45f0 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0xad0>
 41a45b4:      	ldr	x0, [sp, #0xe0]
 41a45b8:      	ldr	s0, [x25, x0]
 41a45bc:      	ldr	x0, [sp, #0xf0]
 41a45c0:      	fadd	s1, s1, s0
 41a45c4:      	cmp	x10, x0
 41a45c8:      	b.le	0x41a45f0 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0xad0>
 41a45cc:      	ldr	x0, [sp, #0xe8]
 41a45d0:      	ldr	s0, [x25, x0]
 41a45d4:      	ldr	x0, [sp, #0xf8]
 41a45d8:      	fadd	s1, s1, s0
 41a45dc:      	cmp	x10, x0
 41a45e0:      	b.le	0x41a45f0 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0xad0>
 41a45e4:      	ldr	x0, [sp, #0x110]
 41a45e8:      	ldr	s0, [x25, x0]
 41a45ec:      	fadd	s1, s1, s0
 41a45f0:      	fmov	d0, x16
 41a45f4:      	sxtw	x0, w15
 41a45f8:      	fmov	d2, x15
 41a45fc:      	fmov	d4, x0
 41a4600:      	ushr	d0, d0, #0x20
 41a4604:      	ldr	s3, [x28]
 41a4608:      	ushr	d2, d2, #0x20
 41a460c:      	add	x25, x25, #0x4
 41a4610:      	ldr	x0, [sp, #0x90]
 41a4614:      	add	x26, x26, #0x4
 41a4618:      	fadd	s0, s1, s0
 41a461c:      	fadd	s0, s0, s4
 41a4620:      	fadd	s0, s0, s2
 41a4624:      	fadd	s0, s3, s0
 41a4628:      	str	s0, [x28]
 41a462c:      	add	x28, x28, x0
 41a4630:      	ldr	x0, [sp, #0x88]
 41a4634:      	cmp	x0, x25
 41a4638:      	b.ne	0x41a4484 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x964>
 41a463c:      	ldp	x25, x26, [sp, #0x40]
 41a4640:      	ldp	x27, x28, [sp, #0x50]
 41a4644:      	ldp	d8, d9, [sp, #0x60]
 41a4648:      	b	0x41a3b88 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x68>
 41a464c:      	cmp	x4, #0x0
 41a4650:      	b.le	0x41a3b88 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x68>
 41a4654:      	ldp	x1, x3, [x1]
 41a4658:      	mov	x5, #0x0                // =0
 41a465c:      	mov	x7, x1
 41a4660:      	mov	x6, x3
 41a4664:      	mov	x9, x6
 41a4668:      	mov	x2, x7
 41a466c:      	mov	x8, #0x0                // =0
 41a4670:      	cmp	x20, #0x0
 41a4674:      	b.le	0x41a469c <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0xb7c>
 41a4678:      	ldr	s0, [x2]
 41a467c:      	add	x8, x8, #0x1
 41a4680:      	ldr	s1, [x9]
 41a4684:      	add	x9, x9, x19
 41a4688:      	fadd	s0, s0, s1
 41a468c:      	str	s0, [x2]
 41a4690:      	add	x2, x2, x0
 41a4694:      	cmp	x20, x8
 41a4698:      	b.ne	0x41a4678 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0xb58>
 41a469c:      	add	x5, x5, #0x1
 41a46a0:      	add	x6, x6, x10
 41a46a4:      	add	x7, x7, x21
 41a46a8:      	cmp	x5, x4
 41a46ac:      	b.ne	0x41a4664 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0xb44>
 41a46b0:      	madd	x1, x5, x21, x1
 41a46b4:      	madd	x5, x5, x10, x3
 41a46b8:      	stp	x1, x5, [x24]
 41a46bc:      	b	0x41a3b88 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x68>
 41a46c0:      	stp	x25, x26, [sp, #0x40]
 41a46c4:      	stp	x27, x28, [sp, #0x50]
 41a46c8:      	cmp	x4, #0x3
 41a46cc:      	b.le	0x41a50d0 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x15b0>
 41a46d0:      	ldp	x25, x28, [x24]
 41a46d4:      	sub	x0, x4, #0x4
 41a46d8:      	and	x22, x0, #0xfffffffffffffffc
 41a46dc:      	mov	x27, #0x0               // =0
 41a46e0:      	add	x22, x22, #0x4
 41a46e4:      	lsl	x23, x21, #2
 41a46e8:      	stp	x24, x4, [sp, #0x90]
 41a46ec:      	mov	x24, x27
 41a46f0:      	mov	x27, x22
 41a46f4:      	add	x26, x25, x21, lsl #1
 41a46f8:      	mov	x22, x10
 41a46fc:      	lsl	x1, x10, #2
 41a4700:      	stp	x1, x0, [sp, #0x80]
 41a4704:      	nop
 41a4708:      	mov	x3, x20
 41a470c:      	mov	x0, x28
 41a4710:      	mov	x2, x22
 41a4714:      	mov	x1, x19
 41a4718:      	bl	0x4178580 <_ZN2at6native12_GLOBAL__N_113multi_row_sumIfLl4ENS1_14CastLoadPolicyIffEEEESt5arrayIT_XT0_EEPKclll>
 41a471c:      	fmov	w3, s0
 41a4720:      	fmov	w5, s1
 41a4724:      	mov	x2, #0x0                // =0
 41a4728:      	ldr	s4, [x25]
 41a472c:      	ldr	x0, [sp, #0x80]
 41a4730:      	fmov	w6, s2
 41a4734:      	bfxil	x2, x3, #0, #32
 41a4738:      	fmov	w3, s3
 41a473c:      	add	x28, x28, x0
 41a4740:      	mov	x1, #0x0                // =0
 41a4744:      	bfi	x2, x5, #32, #32
 41a4748:      	fmov	d0, x2
 41a474c:      	bfxil	x1, x6, #0, #32
 41a4750:      	add	x24, x24, #0x4
 41a4754:      	sxtw	x0, w2
 41a4758:      	fmov	d2, x0
 41a475c:      	ushr	d1, d0, #0x20
 41a4760:      	bfi	x1, x3, #32, #32
 41a4764:      	fadd	s4, s4, s2
 41a4768:      	fmov	d0, x1
 41a476c:      	sxtw	x0, w1
 41a4770:      	fmov	d3, x0
 41a4774:      	ushr	d0, d0, #0x20
 41a4778:      	str	s4, [x25]
 41a477c:      	ldr	s2, [x25, x21]
 41a4780:      	fadd	s1, s2, s1
 41a4784:      	str	s1, [x25, x21]
 41a4788:      	add	x25, x25, x23
 41a478c:      	ldr	s1, [x26]
 41a4790:      	fadd	s1, s1, s3
 41a4794:      	str	s1, [x26]
 41a4798:      	ldr	s1, [x26, x21]
 41a479c:      	fadd	s0, s1, s0
 41a47a0:      	str	s0, [x26, x21]
 41a47a4:      	add	x26, x26, x23
 41a47a8:      	cmp	x24, x27
 41a47ac:      	b.ne	0x41a4708 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0xbe8>
 41a47b0:      	ldp	x0, x24, [sp, #0x88]
 41a47b4:      	mov	x10, x22
 41a47b8:      	ldr	x4, [sp, #0x98]
 41a47bc:      	and	x0, x0, #0xfffffffffffffffc
 41a47c0:      	add	x25, x0, #0x4
 41a47c4:      	cmp	x4, x25
 41a47c8:      	b.le	0x41a4a94 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0xf74>
 41a47cc:      	cmp	x20, #0x0
 41a47d0:      	add	x3, x20, #0x3
 41a47d4:      	csel	x3, x3, x20, lt
 41a47d8:      	negs	x0, x20
 41a47dc:      	and	x1, x20, #0x3
 41a47e0:      	and	x0, x0, #0x3
 41a47e4:      	csneg	x0, x1, x0, mi
 41a47e8:      	and	x16, x3, #0xfffffffffffffffc
 41a47ec:      	ldp	x14, x13, [x24]
 41a47f0:      	sub	x18, x0, #0x1
 41a47f4:      	and	x22, x0, #0xfffffffffffffff8
 41a47f8:      	lsl	x1, x19, #2
 41a47fc:      	asr	x3, x3, #2
 41a4800:      	cmp	x18, #0x6
 41a4804:      	add	x22, x22, x16
 41a4808:      	lsr	x27, x0, #3
 41a480c:      	csel	x22, x16, x22, ls
 41a4810:      	and	x0, x0, #0x7
 41a4814:      	add	x2, x22, #0x3
 41a4818:      	add	x6, x22, #0x5
 41a481c:      	mul	x17, x3, x1
 41a4820:      	add	x30, x22, #0x2
 41a4824:      	add	x5, x22, #0x4
 41a4828:      	add	x7, x22, #0x6
 41a482c:      	stp	x1, x10, [sp, #0x80]
 41a4830:      	madd	x1, x10, x25, x17
 41a4834:      	madd	x24, x21, x25, x14
 41a4838:      	stp	x0, x18, [sp, #0xc8]
 41a483c:      	mul	x0, x19, x22
 41a4840:      	lsl	x28, x19, #1
 41a4844:      	str	x0, [sp, #0xb8]
 41a4848:      	madd	x0, x22, x19, x19
 41a484c:      	stp	x5, x2, [sp, #0xf0]
 41a4850:      	mul	x2, x19, x2
 41a4854:      	add	x23, x28, x19
 41a4858:      	lsl	x26, x19, #3
 41a485c:      	add	x13, x13, x1
 41a4860:      	mul	x1, x6, x19
 41a4864:      	str	x0, [sp, #0xd8]
 41a4868:      	mov	x0, x27
 41a486c:      	str	x2, [sp, #0xe8]
 41a4870:      	add	x2, x22, #0x1
 41a4874:      	mul	x8, x19, x30
 41a4878:      	mov	x22, x20
 41a487c:      	mov	x27, x23
 41a4880:      	mov	x20, x28
 41a4884:      	mov	x23, x25
 41a4888:      	mov	x28, x19
 41a488c:      	mov	x25, x0
 41a4890:      	stp	x21, x3, [sp, #0x90]
 41a4894:      	mov	x21, x13
 41a4898:      	str	x2, [sp, #0xc0]
 41a489c:      	mul	x2, x5, x19
 41a48a0:      	str	x1, [sp, #0x110]
 41a48a4:      	mul	x1, x7, x19
 41a48a8:      	mov	x19, x24
 41a48ac:      	mov	x24, x26
 41a48b0:      	stp	x16, x17, [sp, #0xa0]
 41a48b4:      	str	x4, [sp, #0xb0]
 41a48b8:      	str	x30, [sp, #0xe0]
 41a48bc:      	str	x8, [sp, #0x100]
 41a48c0:      	str	x2, [sp, #0x108]
 41a48c4:      	str	x1, [sp, #0x118]
 41a48c8:      	stp	x7, x6, [sp, #0x120]
 41a48cc:      	mov	x2, x28
 41a48d0:      	ldr	x1, [sp, #0x80]
 41a48d4:      	ldr	x3, [sp, #0x98]
 41a48d8:      	ldr	x0, [sp, #0xa8]
 41a48dc:      	sub	x26, x21, x0
 41a48e0:      	mov	x0, x26
 41a48e4:      	bl	0x4178580 <_ZN2at6native12_GLOBAL__N_113multi_row_sumIfLl4ENS1_14CastLoadPolicyIffEEEESt5arrayIT_XT0_EEPKclll>
 41a48e8:      	fmov	w1, s0
 41a48ec:      	fmov	w3, s1
 41a48f0:      	mov	x15, #0x0               // =0
 41a48f4:      	fmov	w4, s2
 41a48f8:      	mov	x14, #0x0               // =0
 41a48fc:      	bfxil	x15, x1, #0, #32
 41a4900:      	fmov	w1, s3
 41a4904:      	bfxil	x14, x4, #0, #32
 41a4908:      	bfi	x15, x3, #32, #32
 41a490c:      	lsr	w2, w15, #0
 41a4910:      	fmov	d1, x2
 41a4914:      	ldr	x2, [sp, #0xa0]
 41a4918:      	bfi	x14, x1, #32, #32
 41a491c:      	cmp	x2, x22
 41a4920:      	b.ge	0x41a4a44 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0xf24>
 41a4924:      	ldr	x2, [sp, #0xd0]
 41a4928:      	cmp	x2, #0x6
 41a492c:      	b.ls	0x41a49a8 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0xe88>
 41a4930:      	ldr	x0, [sp, #0x80]
 41a4934:      	ptrue	p0.b, vl32
 41a4938:      	mov	x1, x21
 41a493c:      	mov	x4, #0x0                // =0
 41a4940:      	add	x3, x21, x0
 41a4944:      	nop
 41a4948:      	ldr	s4, [x3, x20]
 41a494c:      	add	x4, x4, #0x1
 41a4950:      	ldr	s3, [x3, x28]
 41a4954:      	add	x0, x3, x27
 41a4958:      	ldr	s2, [x3]
 41a495c:      	ld1rw	{ z0.s }, p0/z, [x0]
 41a4960:      	ldr	s5, [x1, x27]
 41a4964:      	insr	z0.s, s4
 41a4968:      	ldr	s4, [x1, x20]
 41a496c:      	insr	z0.s, s3
 41a4970:      	ldr	s3, [x1, x28]
 41a4974:      	insr	z0.s, s2
 41a4978:      	ldr	s2, [x1]
 41a497c:      	insr	z0.s, s5
 41a4980:      	add	x3, x3, x24
 41a4984:      	insr	z0.s, s4
 41a4988:      	add	x1, x1, x24
 41a498c:      	insr	z0.s, s3
 41a4990:      	insr	z0.s, s2
 41a4994:      	fadda	s1, p0, s1, z0.s
 41a4998:      	cmp	x4, x25
 41a499c:      	b.ne	0x41a4948 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0xe28>
 41a49a0:      	ldr	x0, [sp, #0xc8]
 41a49a4:      	cbz	x0, 0x41a4a44 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0xf24>
 41a49a8:      	ldr	x0, [sp, #0xb8]
 41a49ac:      	ldr	s0, [x26, x0]
 41a49b0:      	ldr	x0, [sp, #0xc0]
 41a49b4:      	fadd	s1, s1, s0
 41a49b8:      	cmp	x0, x22
 41a49bc:      	b.ge	0x41a4a44 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0xf24>
 41a49c0:      	ldr	x0, [sp, #0xd8]
 41a49c4:      	ldr	s0, [x26, x0]
 41a49c8:      	ldr	x0, [sp, #0xe0]
 41a49cc:      	fadd	s1, s1, s0
 41a49d0:      	cmp	x0, x22
 41a49d4:      	b.ge	0x41a4a44 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0xf24>
 41a49d8:      	ldr	x0, [sp, #0x100]
 41a49dc:      	ldr	s0, [x26, x0]
 41a49e0:      	ldr	x0, [sp, #0xf8]
 41a49e4:      	fadd	s1, s1, s0
 41a49e8:      	cmp	x0, x22
 41a49ec:      	b.ge	0x41a4a44 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0xf24>
 41a49f0:      	ldr	x0, [sp, #0xe8]
 41a49f4:      	ldr	s0, [x26, x0]
 41a49f8:      	ldr	x0, [sp, #0xf0]
 41a49fc:      	fadd	s1, s1, s0
 41a4a00:      	cmp	x0, x22
 41a4a04:      	b.ge	0x41a4a44 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0xf24>
 41a4a08:      	ldr	x0, [sp, #0x108]
 41a4a0c:      	ldr	s0, [x26, x0]
 41a4a10:      	ldr	x0, [sp, #0x128]
 41a4a14:      	fadd	s1, s1, s0
 41a4a18:      	cmp	x0, x22
 41a4a1c:      	b.ge	0x41a4a44 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0xf24>
 41a4a20:      	ldr	x0, [sp, #0x110]
 41a4a24:      	ldr	s0, [x26, x0]
 41a4a28:      	ldr	x0, [sp, #0x120]
 41a4a2c:      	fadd	s1, s1, s0
 41a4a30:      	cmp	x0, x22
 41a4a34:      	b.ge	0x41a4a44 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0xf24>
 41a4a38:      	ldr	x0, [sp, #0x118]
 41a4a3c:      	ldr	s0, [x26, x0]
 41a4a40:      	fadd	s1, s1, s0
 41a4a44:      	fmov	d0, x15
 41a4a48:      	sxtw	x0, w14
 41a4a4c:      	fmov	d2, x14
 41a4a50:      	fmov	d4, x0
 41a4a54:      	ushr	d0, d0, #0x20
 41a4a58:      	ldr	s3, [x19]
 41a4a5c:      	ushr	d2, d2, #0x20
 41a4a60:      	add	x23, x23, #0x1
 41a4a64:      	ldr	x0, [sp, #0x88]
 41a4a68:      	fadd	s0, s1, s0
 41a4a6c:      	add	x21, x21, x0
 41a4a70:      	ldr	x0, [sp, #0x90]
 41a4a74:      	fadd	s0, s0, s4
 41a4a78:      	fadd	s0, s0, s2
 41a4a7c:      	fadd	s0, s3, s0
 41a4a80:      	str	s0, [x19]
 41a4a84:      	add	x19, x19, x0
 41a4a88:      	ldr	x0, [sp, #0xb0]
 41a4a8c:      	cmp	x23, x0
 41a4a90:      	b.ne	0x41a48cc <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0xdac>
 41a4a94:      	ldp	x19, x20, [sp, #0x10]
 41a4a98:      	ldp	x21, x22, [sp, #0x20]
 41a4a9c:      	ldp	x23, x24, [sp, #0x30]
 41a4aa0:      	ldp	x25, x26, [sp, #0x40]
 41a4aa4:      	ldp	x27, x28, [sp, #0x50]
 41a4aa8:      	ldp	x29, x30, [sp], #0x130
 41a4aac:      	ret
 41a4ab0:      	cmp	x20, #0x0
 41a4ab4:      	stp	x27, x28, [sp, #0x50]
 41a4ab8:      	add	x28, x20, #0x3
 41a4abc:      	csel	x28, x28, x20, lt
 41a4ac0:      	negs	x27, x20
 41a4ac4:      	and	x0, x20, #0x3
 41a4ac8:      	and	x27, x27, #0x3
 41a4acc:      	csneg	x27, x0, x27, mi
 41a4ad0:      	and	x8, x28, #0xfffffffffffffffc
 41a4ad4:      	sub	x12, x27, #0x1
 41a4ad8:      	asr	x28, x28, #2
 41a4adc:      	and	x18, x27, #0xfffffffffffffff8
 41a4ae0:      	stp	x25, x26, [sp, #0x40]
 41a4ae4:      	cmp	x12, #0x6
 41a4ae8:      	ldp	x7, x25, [x24]
 41a4aec:      	add	x18, x18, x8
 41a4af0:      	csel	x18, x8, x18, ls
 41a4af4:      	add	x9, x8, #0x4
 41a4af8:      	mul	x6, x28, x19
 41a4afc:      	lsr	x5, x27, #3
 41a4b00:      	lsl	x0, x19, #2
 41a4b04:      	and	x27, x27, #0x7
 41a4b08:      	mov	x26, #0x0               // =0
 41a4b0c:      	lsl	x22, x19, #1
 41a4b10:      	mul	x15, x18, x19
 41a4b14:      	str	x0, [sp, #0x80]
 41a4b18:      	madd	x14, x18, x19, x19
 41a4b1c:      	mov	x0, x5
 41a4b20:      	mul	x9, x9, x19
 41a4b24:      	mov	x3, x28
 41a4b28:      	mov	x5, x21
 41a4b2c:      	mov	x28, x26
 41a4b30:      	add	x13, x18, #0x1
 41a4b34:      	mov	x26, x7
 41a4b38:      	add	x11, x18, #0x2
 41a4b3c:      	mov	x7, x27
 41a4b40:      	lsl	x23, x19, #3
 41a4b44:      	add	x6, x25, x6, lsl #2
 41a4b48:      	add	x24, x22, x19
 41a4b4c:      	mov	x27, x18
 41a4b50:      	mov	x21, x0
 41a4b54:      	ldr	x1, [sp, #0x80]
 41a4b58:      	mov	x0, x25
 41a4b5c:      	mov	x2, x19
 41a4b60:      	stp	x3, x10, [sp, #0x88]
 41a4b64:      	stp	x5, x8, [sp, #0x98]
 41a4b68:      	stp	x14, x6, [sp, #0xa8]
 41a4b6c:      	stp	x9, x11, [sp, #0xb8]
 41a4b70:      	stp	x13, x15, [sp, #0xc8]
 41a4b74:      	stp	x12, x4, [sp, #0xd8]
 41a4b78:      	str	x7, [sp, #0xe8]
 41a4b7c:      	bl	0x4178580 <_ZN2at6native12_GLOBAL__N_113multi_row_sumIfLl4ENS1_14CastLoadPolicyIffEEEESt5arrayIT_XT0_EEPKclll>
 41a4b80:      	fmov	w0, s0
 41a4b84:      	fmov	w1, s1
 41a4b88:      	ldp	x5, x8, [sp, #0x98]
 41a4b8c:      	fmov	w2, s2
 41a4b90:      	mov	x17, #0x0               // =0
 41a4b94:      	mov	x16, #0x0               // =0
 41a4b98:      	bfxil	x17, x0, #0, #32
 41a4b9c:      	fmov	w0, s3
 41a4ba0:      	ldp	x3, x10, [sp, #0x88]
 41a4ba4:      	bfxil	x16, x2, #0, #32
 41a4ba8:      	bfi	x17, x1, #32, #32
 41a4bac:      	ldp	x14, x6, [sp, #0xa8]
 41a4bb0:      	bfi	x16, x0, #32, #32
 41a4bb4:      	ldp	x9, x11, [sp, #0xb8]
 41a4bb8:      	lsr	w0, w17, #0
 41a4bbc:      	ldp	x13, x15, [sp, #0xc8]
 41a4bc0:      	fmov	d1, x0
 41a4bc4:      	ldp	x12, x4, [sp, #0xd8]
 41a4bc8:      	ldr	x7, [sp, #0xe8]
 41a4bcc:      	cmp	x8, x20
 41a4bd0:      	b.ge	0x41a4cd4 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x11b4>
 41a4bd4:      	cmp	x12, #0x6
 41a4bd8:      	b.ls	0x41a4c48 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x1128>
 41a4bdc:      	add	x0, x25, x9
 41a4be0:      	mov	x1, x6
 41a4be4:      	mov	x2, #0x0                // =0
 41a4be8:      	ptrue	p0.b, vl32
 41a4bec:      	ldr	s4, [x0, x22]
 41a4bf0:      	add	x2, x2, #0x1
 41a4bf4:      	ldr	s3, [x0, x19]
 41a4bf8:      	add	x18, x0, x24
 41a4bfc:      	ldr	s2, [x0]
 41a4c00:      	ld1rw	{ z0.s }, p0/z, [x18]
 41a4c04:      	ldr	s5, [x1, x24]
 41a4c08:      	insr	z0.s, s4
 41a4c0c:      	ldr	s4, [x1, x22]
 41a4c10:      	insr	z0.s, s3
 41a4c14:      	ldr	s3, [x1, x19]
 41a4c18:      	insr	z0.s, s2
 41a4c1c:      	ldr	s2, [x1]
 41a4c20:      	insr	z0.s, s5
 41a4c24:      	add	x0, x0, x23
 41a4c28:      	insr	z0.s, s4
 41a4c2c:      	add	x1, x1, x23
 41a4c30:      	insr	z0.s, s3
 41a4c34:      	insr	z0.s, s2
 41a4c38:      	fadda	s1, p0, s1, z0.s
 41a4c3c:      	cmp	x2, x21
 41a4c40:      	b.ne	0x41a4bec <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x10cc>
 41a4c44:      	cbz	x7, 0x41a4cd4 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x11b4>
 41a4c48:      	ldr	s0, [x25, x15]
 41a4c4c:      	fadd	s1, s1, s0
 41a4c50:      	cmp	x13, x20
 41a4c54:      	b.ge	0x41a4cd4 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x11b4>
 41a4c58:      	ldr	s0, [x25, x14]
 41a4c5c:      	fadd	s1, s1, s0
 41a4c60:      	cmp	x11, x20
 41a4c64:      	b.ge	0x41a4cd4 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x11b4>
 41a4c68:      	mul	x1, x19, x11
 41a4c6c:      	add	x0, x27, #0x3
 41a4c70:      	ldr	s0, [x25, x1]
 41a4c74:      	fadd	s1, s1, s0
 41a4c78:      	cmp	x0, x20
 41a4c7c:      	b.ge	0x41a4cd4 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x11b4>
 41a4c80:      	mul	x0, x19, x0
 41a4c84:      	add	x1, x27, #0x4
 41a4c88:      	ldr	s0, [x25, x0]
 41a4c8c:      	fadd	s1, s1, s0
 41a4c90:      	cmp	x1, x20
 41a4c94:      	b.ge	0x41a4cd4 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x11b4>
 41a4c98:      	add	x0, x19, x0
 41a4c9c:      	add	x1, x27, #0x5
 41a4ca0:      	ldr	s0, [x25, x0]
 41a4ca4:      	fadd	s1, s1, s0
 41a4ca8:      	cmp	x1, x20
 41a4cac:      	b.ge	0x41a4cd4 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x11b4>
 41a4cb0:      	add	x0, x19, x0
 41a4cb4:      	add	x1, x27, #0x6
 41a4cb8:      	ldr	s0, [x25, x0]
 41a4cbc:      	fadd	s1, s1, s0
 41a4cc0:      	cmp	x1, x20
 41a4cc4:      	b.ge	0x41a4cd4 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x11b4>
 41a4cc8:      	add	x1, x25, x19
 41a4ccc:      	ldr	s0, [x1, x0]
 41a4cd0:      	fadd	s1, s1, s0
 41a4cd4:      	fmov	d0, x17
 41a4cd8:      	sxtw	x0, w16
 41a4cdc:      	fmov	d2, x16
 41a4ce0:      	fmov	d4, x0
 41a4ce4:      	ushr	d0, d0, #0x20
 41a4ce8:      	ldr	s3, [x26]
 41a4cec:      	ushr	d2, d2, #0x20
 41a4cf0:      	add	x28, x28, #0x1
 41a4cf4:      	add	x25, x25, x10
 41a4cf8:      	add	x6, x6, x10
 41a4cfc:      	fadd	s0, s1, s0
 41a4d00:      	fadd	s0, s0, s4
 41a4d04:      	fadd	s0, s0, s2
 41a4d08:      	fadd	s0, s3, s0
 41a4d0c:      	str	s0, [x26]
 41a4d10:      	add	x26, x26, x5
 41a4d14:      	cmp	x28, x4
 41a4d18:      	b.eq	0x41a4a94 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0xf74>
 41a4d1c:      	b	0x41a4b54 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x1034>
 41a4d20:      	cmp	x4, #0x0
 41a4d24:      	b.le	0x41a3b88 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x68>
 41a4d28:      	ldp	x13, x8, [x24]
 41a4d2c:      	ptrue	p0.b, vl32
 41a4d30:      	asr	x6, x20, #5
 41a4d34:      	pfalse	p3.b
 41a4d38:      	asr	x11, x20, #3
 41a4d3c:      	mov	x14, #0x0               // =0
 41a4d40:      	lsl	x17, x6, #2
 41a4d44:      	lsl	x5, x6, #7
 41a4d48:      	cmp	x11, x17
 41a4d4c:      	neg	x16, x5
 41a4d50:      	csel	x12, x11, x17, ge
 41a4d54:      	stp	d8, d9, [sp, #0x60]
 41a4d58:      	sub	x16, x16, x8
 41a4d5c:      	lsl	x18, x12, #3
 41a4d60:      	add	x5, x8, x5
 41a4d64:      	lsl	x12, x12, #5
 41a4d68:      	mov	x7, x8
 41a4d6c:      	add	x9, x8, x11, lsl #5
 41a4d70:      	sub	x15, x20, x18
 41a4d74:      	whilelo	p2.s, xzr, x15
 41a4d78:      	str	d10, [sp, #0x70]
 41a4d7c:      	cmp	x20, #0x5f
 41a4d80:      	b.le	0x41a51ac <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x168c>
 41a4d84:      	sub	x1, x6, #0x1
 41a4d88:      	mov	w0, #0x40               // =64
 41a4d8c:      	clz	x1, x1
 41a4d90:      	sub	w0, w0, w1
 41a4d94:      	cmp	w0, #0x13
 41a4d98:      	b.le	0x41a5198 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x1678>
 41a4d9c:      	sbfx	x0, x0, #2, #30
 41a4da0:      	mov	w3, #0x1                // =1
 41a4da4:      	mov	w1, w0
 41a4da8:      	lsl	w3, w3, w0
 41a4dac:      	sxtw	x3, w3
 41a4db0:      	sub	x2, x3, #0x1
 41a4db4:      	cmp	x6, x3
 41a4db8:      	b.lt	0x41a51e4 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x16c4>
 41a4dbc:      	lsl	x0, x0, #1
 41a4dc0:      	lsl	x23, x3, #7
 41a4dc4:      	lsl	x22, x2, x1
 41a4dc8:      	add	x1, x23, x7
 41a4dcc:      	lsl	x19, x2, x0
 41a4dd0:      	mov	x2, x3
 41a4dd4:      	mov	x0, #0x0                // =0
 41a4dd8:      	mov	z16.s, #0x0             // =0
 41a4ddc:      	mov	z22.d, z16.d
 41a4de0:      	mov	z24.d, z16.d
 41a4de4:      	mov	z23.d, z16.d
 41a4de8:      	mov	z17.d, z16.d
 41a4dec:      	mov	z20.d, z16.d
 41a4df0:      	mov	z21.d, z16.d
 41a4df4:      	mov	z19.d, z16.d
 41a4df8:      	mov	z8.d, z16.d
 41a4dfc:      	mov	z9.d, z16.d
 41a4e00:      	mov	z10.d, z16.d
 41a4e04:      	mov	z18.d, z16.d
 41a4e08:      	add	x0, x7, x0, lsl #7
 41a4e0c:      	mov	z0.s, #0x0              // =0
 41a4e10:      	mov	z3.d, z0.d
 41a4e14:      	mov	z2.d, z0.d
 41a4e18:      	mov	z1.d, z0.d
 41a4e1c:      	nop
 41a4e20:      	ld1w	{ z7.s }, p0/z, [x0]
 41a4e24:      	ld1w	{ z6.s }, p0/z, [x0, #0x1, mul vl]
 41a4e28:      	ld1w	{ z5.s }, p0/z, [x0, #0x2, mul vl]
 41a4e2c:      	ld1w	{ z4.s }, p0/z, [x0, #0x3, mul vl]
 41a4e30:      	add	x0, x0, #0x80
 41a4e34:      	fadd	z1.s, z1.s, z7.s
 41a4e38:      	fadd	z2.s, z2.s, z6.s
 41a4e3c:      	fadd	z3.s, z3.s, z5.s
 41a4e40:      	fadd	z0.s, z0.s, z4.s
 41a4e44:      	cmp	x1, x0
 41a4e48:      	b.ne	0x41a4e20 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x1300>
 41a4e4c:      	mov	x0, x2
 41a4e50:      	fadd	z18.s, z18.s, z1.s
 41a4e54:      	fadd	z10.s, z10.s, z2.s
 41a4e58:      	fadd	z9.s, z9.s, z3.s
 41a4e5c:      	fadd	z8.s, z8.s, z0.s
 41a4e60:      	tst	x2, x22
 41a4e64:      	b.ne	0x41a4eb0 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x1390>
 41a4e68:      	fadd	z19.s, z19.s, z18.s
 41a4e6c:      	fadd	z21.s, z21.s, z10.s
 41a4e70:      	fadd	z20.s, z20.s, z9.s
 41a4e74:      	fadd	z17.s, z17.s, z8.s
 41a4e78:      	tst	x2, x19
 41a4e7c:      	b.ne	0x41a50d8 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x15b8>
 41a4e80:      	fadd	z16.s, z16.s, z17.s
 41a4e84:      	fadd	z23.s, z23.s, z19.s
 41a4e88:      	mov	z17.s, #0x0             // =0
 41a4e8c:      	fadd	z24.s, z24.s, z21.s
 41a4e90:      	fadd	z22.s, z22.s, z20.s
 41a4e94:      	mov	z21.d, z17.d
 41a4e98:      	mov	z20.d, z17.d
 41a4e9c:      	mov	z19.d, z17.d
 41a4ea0:      	mov	z8.d, z17.d
 41a4ea4:      	mov	z9.d, z17.d
 41a4ea8:      	mov	z10.d, z17.d
 41a4eac:      	mov	z18.d, z17.d
 41a4eb0:      	add	x2, x3, x2
 41a4eb4:      	add	x1, x1, x23
 41a4eb8:      	cmp	x6, x2
 41a4ebc:      	b.ge	0x41a4e08 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x12e8>
 41a4ec0:      	cmp	x6, x0
 41a4ec4:      	b.le	0x41a5224 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x1704>
 41a4ec8:      	add	x0, x7, x0, lsl #7
 41a4ecc:      	mov	z1.s, #0x0              // =0
 41a4ed0:      	mov	z3.d, z1.d
 41a4ed4:      	mov	z2.d, z1.d
 41a4ed8:      	mov	z0.d, z1.d
 41a4edc:      	ld1w	{ z7.s }, p0/z, [x0]
 41a4ee0:      	ld1w	{ z6.s }, p0/z, [x0, #0x1, mul vl]
 41a4ee4:      	ld1w	{ z5.s }, p0/z, [x0, #0x2, mul vl]
 41a4ee8:      	ld1w	{ z4.s }, p0/z, [x0, #0x3, mul vl]
 41a4eec:      	add	x0, x0, #0x80
 41a4ef0:      	fadd	z0.s, z0.s, z7.s
 41a4ef4:      	fadd	z2.s, z2.s, z6.s
 41a4ef8:      	fadd	z3.s, z3.s, z5.s
 41a4efc:      	fadd	z1.s, z1.s, z4.s
 41a4f00:      	cmp	x5, x0
 41a4f04:      	b.ne	0x41a4edc <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x13bc>
 41a4f08:      	fadd	z0.s, z0.s, z18.s
 41a4f0c:      	fadd	z2.s, z2.s, z10.s
 41a4f10:      	fadd	z0.s, z0.s, z19.s
 41a4f14:      	fadd	z2.s, z2.s, z21.s
 41a4f18:      	fadd	z3.s, z3.s, z9.s
 41a4f1c:      	fadd	z1.s, z1.s, z8.s
 41a4f20:      	fadd	z3.s, z3.s, z20.s
 41a4f24:      	fadd	z1.s, z1.s, z17.s
 41a4f28:      	mov	x0, x5
 41a4f2c:      	fadd	z0.s, z0.s, z23.s
 41a4f30:      	fadd	z2.s, z2.s, z24.s
 41a4f34:      	fadd	z3.s, z3.s, z22.s
 41a4f38:      	fadd	z1.s, z1.s, z16.s
 41a4f3c:      	cmp	x11, x17
 41a4f40:      	b.le	0x41a4f58 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x1438>
 41a4f44:      	ld1w	{ z4.s }, p0/z, [x0]
 41a4f48:      	add	x0, x0, #0x20
 41a4f4c:      	fadd	z0.s, z0.s, z4.s
 41a4f50:      	cmp	x0, x9
 41a4f54:      	b.ne	0x41a4f44 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x1424>
 41a4f58:      	fadd	z0.s, z0.s, z2.s
 41a4f5c:      	fadd	z0.s, z0.s, z3.s
 41a4f60:      	fadd	z0.s, z0.s, z1.s
 41a4f64:      	cmp	x18, x20
 41a4f68:      	b.ge	0x41a521c <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x16fc>
 41a4f6c:      	add	x0, x5, x16
 41a4f70:      	movi	v1.2s, #0x0
 41a4f74:      	add	x0, x0, x12
 41a4f78:      	mov	x1, #0x0                // =0
 41a4f7c:      	add	x0, x8, x0
 41a4f80:      	mov	p1.b, p2.b
 41a4f84:      	ld1w	{ z2.s }, p1/z, [x0, x1, lsl #2]
 41a4f88:      	add	x1, x1, #0x8
 41a4f8c:      	fadda	s1, p1, s1, z2.s
 41a4f90:      	whilelo	p1.s, x1, x15
 41a4f94:      	b.ne	0x41a4f84 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x1464>
 41a4f98:      	mov	s8, v0.s[1]
 41a4f9c:      	mov	z5.s, z0.s[4]
 41a4fa0:      	fadd	s1, s1, s0
 41a4fa4:      	mov	z4.s, z0.s[5]
 41a4fa8:      	mov	s7, v0.s[2]
 41a4fac:      	mov	z3.s, z0.s[6]
 41a4fb0:      	mov	s6, v0.s[3]
 41a4fb4:      	lastb	s0, p3, z0.s
 41a4fb8:      	ldr	s2, [x13]
 41a4fbc:      	add	x14, x14, #0x1
 41a4fc0:      	fadd	s1, s8, s1
 41a4fc4:      	add	x7, x7, x10
 41a4fc8:      	add	x5, x5, x10
 41a4fcc:      	add	x9, x9, x10
 41a4fd0:      	fadd	s1, s7, s1
 41a4fd4:      	fadd	s1, s6, s1
 41a4fd8:      	fadd	s1, s5, s1
 41a4fdc:      	fadd	s1, s4, s1
 41a4fe0:      	fadd	s1, s3, s1
 41a4fe4:      	fadd	s0, s0, s1
 41a4fe8:      	fadd	s0, s2, s0
 41a4fec:      	str	s0, [x13]
 41a4ff0:      	add	x13, x13, x21
 41a4ff4:      	cmp	x4, x14
 41a4ff8:      	b.ne	0x41a4d7c <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x125c>
 41a4ffc:      	ldp	d8, d9, [sp, #0x60]
 41a5000:      	ldr	d10, [sp, #0x70]
 41a5004:      	b	0x41a3b88 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x68>
 41a5008:      	mov	z6.s, #0x0              // =0
 41a500c:      	mov	z17.d, z6.d
 41a5010:      	mov	z18.d, z6.d
 41a5014:      	mov	z7.d, z6.d
 41a5018:      	b	0x41a3d7c <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x25c>
 41a501c:      	mov	z21.s, #0x0             // =0
 41a5020:      	mov	x1, #0x0                // =0
 41a5024:      	mov	z23.d, z21.d
 41a5028:      	mov	z24.d, z21.d
 41a502c:      	mov	z22.d, z21.d
 41a5030:      	mov	z5.d, z21.d
 41a5034:      	mov	z19.d, z21.d
 41a5038:      	mov	z20.d, z21.d
 41a503c:      	mov	z16.d, z21.d
 41a5040:      	mov	z6.d, z21.d
 41a5044:      	mov	z17.d, z21.d
 41a5048:      	mov	z18.d, z21.d
 41a504c:      	mov	z7.d, z21.d
 41a5050:      	b	0x41a3d8c <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x26c>
 41a5054:      	cmp	x4, #0x7
 41a5058:      	b.le	0x41a3b78 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x58>
 41a505c:      	stp	x25, x26, [sp, #0x40]
 41a5060:      	stp	x27, x28, [sp, #0x50]
 41a5064:      	b	0x41a3bbc <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x9c>
 41a5068:      	mov	z0.s, #0x0              // =0
 41a506c:      	mov	z2.d, z0.d
 41a5070:      	mov	z3.d, z0.d
 41a5074:      	mov	z1.d, z0.d
 41a5078:      	b	0x41a3dd8 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x2b8>
 41a507c:      	ldr	d10, [sp, #0x70]
 41a5080:      	b	0x41a4384 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x864>
 41a5084:      	mov	z6.s, #0x0              // =0
 41a5088:      	mov	z16.d, z6.d
 41a508c:      	mov	z18.d, z6.d
 41a5090:      	mov	z17.d, z6.d
 41a5094:      	b	0x41a41f8 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x6d8>
 41a5098:      	mov	z7.s, #0x0              // =0
 41a509c:      	mov	x11, #0x0               // =0
 41a50a0:      	mov	z22.d, z7.d
 41a50a4:      	mov	z24.d, z7.d
 41a50a8:      	mov	z23.d, z7.d
 41a50ac:      	mov	z5.d, z7.d
 41a50b0:      	mov	z20.d, z7.d
 41a50b4:      	mov	z19.d, z7.d
 41a50b8:      	mov	z21.d, z7.d
 41a50bc:      	mov	z6.d, z7.d
 41a50c0:      	mov	z16.d, z7.d
 41a50c4:      	mov	z18.d, z7.d
 41a50c8:      	mov	z17.d, z7.d
 41a50cc:      	b	0x41a420c <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x6ec>
 41a50d0:      	mov	x25, #0x0               // =0
 41a50d4:      	b	0x41a47c4 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0xca4>
 41a50d8:      	mov	z8.s, #0x0              // =0
 41a50dc:      	mov	z9.d, z8.d
 41a50e0:      	mov	z10.d, z8.d
 41a50e4:      	mov	z18.d, z8.d
 41a50e8:      	b	0x41a4eb0 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x1390>
 41a50ec:      	mov	z1.s, #0x0              // =0
 41a50f0:      	mov	z2.d, z1.d
 41a50f4:      	mov	z3.d, z1.d
 41a50f8:      	mov	z0.d, z1.d
 41a50fc:      	b	0x41a4264 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x744>
 41a5100:      	lsl	x28, x21, #1
 41a5104:      	lsl	x23, x21, #2
 41a5108:      	add	x13, x28, x21
 41a510c:      	lsl	x25, x21, #3
 41a5110:      	ldp	x15, x1, [x24]
 41a5114:      	lsl	x0, x13, #1
 41a5118:      	add	x14, x23, x21
 41a511c:      	sub	x16, x25, x21
 41a5120:      	mov	x2, #0x0                // =0
 41a5124:      	b	0x41a4054 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x534>
 41a5128:      	mov	z22.s, #0x0             // =0
 41a512c:      	mov	x1, #0x0                // =0
 41a5130:      	mov	z20.d, z22.d
 41a5134:      	mov	z16.d, z22.d
 41a5138:      	mov	z7.d, z22.d
 41a513c:      	mov	z5.d, z22.d
 41a5140:      	mov	z6.d, z22.d
 41a5144:      	mov	z19.d, z22.d
 41a5148:      	mov	z17.d, z22.d
 41a514c:      	mov	z18.d, z22.d
 41a5150:      	mov	z21.d, z22.d
 41a5154:      	mov	z23.d, z22.d
 41a5158:      	mov	z24.d, z22.d
 41a515c:      	b	0x41a3d94 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x274>
 41a5160:      	mov	z7.s, #0x0              // =0
 41a5164:      	mov	x11, #0x0               // =0
 41a5168:      	mov	z22.d, z7.d
 41a516c:      	mov	z18.d, z7.d
 41a5170:      	mov	z17.d, z7.d
 41a5174:      	mov	z24.d, z7.d
 41a5178:      	mov	z23.d, z7.d
 41a517c:      	mov	z16.d, z7.d
 41a5180:      	mov	z21.d, z7.d
 41a5184:      	mov	z5.d, z7.d
 41a5188:      	mov	z20.d, z7.d
 41a518c:      	mov	z19.d, z7.d
 41a5190:      	mov	z6.d, z7.d
 41a5194:      	b	0x41a4214 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x6f4>
 41a5198:      	mov	x0, #0x4                // =4
 41a519c:      	mov	x2, #0xf                // =15
 41a51a0:      	mov	w1, w0
 41a51a4:      	mov	x3, #0x10               // =16
 41a51a8:      	b	0x41a4db4 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x1294>
 41a51ac:      	mov	z16.s, #0x0             // =0
 41a51b0:      	mov	x0, #0x0                // =0
 41a51b4:      	mov	z22.d, z16.d
 41a51b8:      	mov	z24.d, z16.d
 41a51bc:      	mov	z23.d, z16.d
 41a51c0:      	mov	z17.d, z16.d
 41a51c4:      	mov	z20.d, z16.d
 41a51c8:      	mov	z21.d, z16.d
 41a51cc:      	mov	z19.d, z16.d
 41a51d0:      	mov	z8.d, z16.d
 41a51d4:      	mov	z9.d, z16.d
 41a51d8:      	mov	z10.d, z16.d
 41a51dc:      	mov	z18.d, z16.d
 41a51e0:      	b	0x41a4ec0 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x13a0>
 41a51e4:      	mov	z16.s, #0x0             // =0
 41a51e8:      	mov	x0, #0x0                // =0
 41a51ec:      	mov	z18.d, z16.d
 41a51f0:      	mov	z21.d, z16.d
 41a51f4:      	mov	z24.d, z16.d
 41a51f8:      	mov	z10.d, z16.d
 41a51fc:      	mov	z8.d, z16.d
 41a5200:      	mov	z9.d, z16.d
 41a5204:      	mov	z20.d, z16.d
 41a5208:      	mov	z17.d, z16.d
 41a520c:      	mov	z19.d, z16.d
 41a5210:      	mov	z22.d, z16.d
 41a5214:      	mov	z23.d, z16.d
 41a5218:      	b	0x41a4ec8 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x13a8>
 41a521c:      	movi	v1.2s, #0x0
 41a5220:      	b	0x41a4f98 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x1478>
 41a5224:      	mov	z1.s, #0x0              // =0
 41a5228:      	mov	z3.d, z1.d
 41a522c:      	mov	z2.d, z1.d
 41a5230:      	mov	z0.d, z1.d
 41a5234:      	b	0x41a4f08 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x13e8>
