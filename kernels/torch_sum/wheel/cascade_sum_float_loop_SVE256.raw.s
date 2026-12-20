00000000041a3b20 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll>:
 41a3b20: a9ad7bfd     	stp	x29, x30, [sp, #-0x130]!
 41a3b24: 910003fd     	mov	x29, sp
 41a3b28: a90153f3     	stp	x19, x20, [sp, #0x10]
 41a3b2c: aa0303f4     	mov	x20, x3
 41a3b30: a9404c40     	ldp	x0, x19, [x2]
 41a3b34: a9025bf5     	stp	x21, x22, [sp, #0x20]
 41a3b38: a90363f7     	stp	x23, x24, [sp, #0x30]
 41a3b3c: aa0103f8     	mov	x24, x1
 41a3b40: a9412855     	ldp	x21, x10, [x2, #0x10]
 41a3b44: b4000120     	cbz	x0, 0x41a3b68 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x48>
 41a3b48: b5005835     	cbnz	x21, 0x41a464c <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0xb2c>
 41a3b4c: aa1303e2     	mov	x2, x19
 41a3b50: aa0403e1     	mov	x1, x4
 41a3b54: aa0a03f3     	mov	x19, x10
 41a3b58: aa0303e4     	mov	x4, x3
 41a3b5c: aa0203ea     	mov	x10, x2
 41a3b60: aa0103f4     	mov	x20, x1
 41a3b64: aa0003f5     	mov	x21, x0
 41a3b68: f100127f     	cmp	x19, #0x4
 41a3b6c: 54000180     	b.eq	0x41a3b9c <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x7c>
 41a3b70: f100115f     	cmp	x10, #0x4
 41a3b74: 5400a700     	b.eq	0x41a5054 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x1534>
 41a3b78: eb13015f     	cmp	x10, x19
 41a3b7c: 54005a2d     	b.le	0x41a46c0 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0xba0>
 41a3b80: f100009f     	cmp	x4, #0x0
 41a3b84: 5400796c     	b.gt	0x41a4ab0 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0xf90>
 41a3b88: a94153f3     	ldp	x19, x20, [sp, #0x10]
 41a3b8c: a9425bf5     	ldp	x21, x22, [sp, #0x20]
 41a3b90: a94363f7     	ldp	x23, x24, [sp, #0x30]
 41a3b94: a8d37bfd     	ldp	x29, x30, [sp], #0x130
 41a3b98: d65f03c0     	ret
 41a3b9c: f1001e9f     	cmp	x20, #0x7
 41a3ba0: 54008c0c     	b.gt	0x41a4d20 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x1200>
 41a3ba4: f100115f     	cmp	x10, #0x4
 41a3ba8: 54fffe81     	b.ne	0x41a3b78 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x58>
 41a3bac: a9046bf9     	stp	x25, x26, [sp, #0x40]
 41a3bb0: a90573fb     	stp	x27, x28, [sp, #0x50]
 41a3bb4: f1001c9f     	cmp	x4, #0x7
 41a3bb8: 5400588d     	b.le	0x41a46c8 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0xba8>
 41a3bbc: 6d0627e8     	stp	d8, d9, [sp, #0x60]
 41a3bc0: f1007c9f     	cmp	x4, #0x1f
 41a3bc4: 5400a9ed     	b.le	0x41a5100 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x15e0>
 41a3bc8: d1000680     	sub	x0, x20, #0x1
 41a3bcc: 5280081a     	mov	w26, #0x40              // =64
 41a3bd0: dac01000     	clz	x0, x0
 41a3bd4: d37ffaac     	lsl	x12, x21, #1
 41a3bd8: a940070f     	ldp	x15, x1, [x24]
 41a3bdc: 2518e140     	ptrue	p0.b, vl32
 41a3be0: 4b00035a     	sub	w26, w26, w0
 41a3be4: 2518e401     	pfalse	p1.b
 41a3be8: 52800020     	mov	w0, #0x1                // =1
 41a3bec: 8b15018d     	add	x13, x12, x21
 41a3bf0: 93427f5b     	sbfx	x27, x26, #2, #30
 41a3bf4: d37df2b9     	lsl	x25, x21, #3
 41a3bf8: d37ef6a9     	lsl	x9, x21, #2
 41a3bfc: 8b0d0ea7     	add	x7, x21, x13, lsl #3
 41a3c00: 1adb2000     	lsl	w0, w0, w27
 41a3c04: d37ceeb1     	lsl	x17, x21, #4
 41a3c08: 93407c1e     	sxtw	x30, w0
 41a3c0c: 8b1901e8     	add	x8, x15, x25
 41a3c10: d10007c0     	sub	x0, x30, #0x1
 41a3c14: aa0c03fc     	mov	x28, x12
 41a3c18: cb150330     	sub	x16, x25, x21
 41a3c1c: 8b15012e     	add	x14, x9, x21
 41a3c20: cb150231     	sub	x17, x17, x21
 41a3c24: d37beab7     	lsl	x23, x21, #5
 41a3c28: cb1507f6     	neg	x22, x21, lsl #1
 41a3c2c: 8b0701e7     	add	x7, x15, x7
 41a3c30: 8b190105     	add	x5, x8, x25
 41a3c34: aa0f03e6     	mov	x6, x15
 41a3c38: aa0103ea     	mov	x10, x1
 41a3c3c: cb0902b8     	sub	x24, x21, x9
 41a3c40: a908bfe0     	stp	x0, x15, [sp, #0x88]
 41a3c44: aa0103e0     	mov	x0, x1
 41a3c48: d2800012     	mov	x18, #0x0               // =0
 41a3c4c: fd003bea     	str	d10, [sp, #0x70]
 41a3c50: f1000a9f     	cmp	x20, #0x2
 41a3c54: 54009e4d     	b.le	0x41a501c <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x14fc>
 41a3c58: f94047e1     	ldr	x1, [sp, #0x88]
 41a3c5c: 7100535f     	cmp	w26, #0x14
 41a3c60: d2800202     	mov	x2, #0x10               // =16
 41a3c64: 9a82a3c2     	csel	x2, x30, x2, ge
 41a3c68: d2800083     	mov	x3, #0x4                // =4
 41a3c6c: 5280008f     	mov	w15, #0x4               // =4
 41a3c70: d28001eb     	mov	x11, #0xf               // =15
 41a3c74: 9a83a363     	csel	x3, x27, x3, ge
 41a3c78: 1a8fa36f     	csel	w15, w27, w15, ge
 41a3c7c: 9a8ba02b     	csel	x11, x1, x11, ge
 41a3c80: eb14005f     	cmp	x2, x20
 41a3c84: 5400a52c     	b.gt	0x41a5128 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x1608>
 41a3c88: d37ff863     	lsl	x3, x3, #1
 41a3c8c: 9acf216f     	lsl	x15, x11, x15
 41a3c90: d2800001     	mov	x1, #0x0                // =0
 41a3c94: f90043f5     	str	x21, [sp, #0x80]
 41a3c98: 9ac3216b     	lsl	x11, x11, x3
 41a3c9c: aa0203e3     	mov	x3, x2
 41a3ca0: 25b8c015     	mov	z21.s, #0x0             // =0
 41a3ca4: 047532b7     	mov	z23.d, z21.d
 41a3ca8: 047532b8     	mov	z24.d, z21.d
 41a3cac: 047532b6     	mov	z22.d, z21.d
 41a3cb0: 047532a5     	mov	z5.d, z21.d
 41a3cb4: 047532b3     	mov	z19.d, z21.d
 41a3cb8: 047532b4     	mov	z20.d, z21.d
 41a3cbc: 047532b0     	mov	z16.d, z21.d
 41a3cc0: 047532a6     	mov	z6.d, z21.d
 41a3cc4: 047532b1     	mov	z17.d, z21.d
 41a3cc8: 047532b2     	mov	z18.d, z21.d
 41a3ccc: 047532a7     	mov	z7.d, z21.d
 41a3cd0: 9b132821     	madd	x1, x1, x19, x10
 41a3cd4: d2800015     	mov	x21, #0x0               // =0
 41a3cd8: 25b8c000     	mov	z0.s, #0x0              // =0
 41a3cdc: 04603003     	mov	z3.d, z0.d
 41a3ce0: 04603002     	mov	z2.d, z0.d
 41a3ce4: 04603001     	mov	z1.d, z0.d
 41a3ce8: a540a028     	ld1w	{ z8.s }, p0/z, [x1]
 41a3cec: a541a024     	ld1w	{ z4.s }, p0/z, [x1, #0x1, mul vl]
 41a3cf0: 910006b5     	add	x21, x21, #0x1
 41a3cf4: 65880021     	fadd	z1.s, z1.s, z8.s
 41a3cf8: 65840042     	fadd	z2.s, z2.s, z4.s
 41a3cfc: a542a028     	ld1w	{ z8.s }, p0/z, [x1, #0x2, mul vl]
 41a3d00: a543a024     	ld1w	{ z4.s }, p0/z, [x1, #0x3, mul vl]
 41a3d04: 65880063     	fadd	z3.s, z3.s, z8.s
 41a3d08: 8b130021     	add	x1, x1, x19
 41a3d0c: 65840000     	fadd	z0.s, z0.s, z4.s
 41a3d10: eb0202bf     	cmp	x21, x2
 41a3d14: 54fffea1     	b.ne	0x41a3ce8 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x1c8>
 41a3d18: aa0303e1     	mov	x1, x3
 41a3d1c: 658100e7     	fadd	z7.s, z7.s, z1.s
 41a3d20: 65820252     	fadd	z18.s, z18.s, z2.s
 41a3d24: 65830231     	fadd	z17.s, z17.s, z3.s
 41a3d28: 658000c6     	fadd	z6.s, z6.s, z0.s
 41a3d2c: ea0301ff     	tst	x15, x3
 41a3d30: 54000261     	b.ne	0x41a3d7c <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x25c>
 41a3d34: 65870210     	fadd	z16.s, z16.s, z7.s
 41a3d38: 65920294     	fadd	z20.s, z20.s, z18.s
 41a3d3c: 65910273     	fadd	z19.s, z19.s, z17.s
 41a3d40: 658600a5     	fadd	z5.s, z5.s, z6.s
 41a3d44: ea03017f     	tst	x11, x3
 41a3d48: 54009601     	b.ne	0x41a5008 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x14e8>
 41a3d4c: 658502b5     	fadd	z21.s, z21.s, z5.s
 41a3d50: 659002d6     	fadd	z22.s, z22.s, z16.s
 41a3d54: 25b8c005     	mov	z5.s, #0x0              // =0
 41a3d58: 65940318     	fadd	z24.s, z24.s, z20.s
 41a3d5c: 659302f7     	fadd	z23.s, z23.s, z19.s
 41a3d60: 046530b4     	mov	z20.d, z5.d
 41a3d64: 046530b3     	mov	z19.d, z5.d
 41a3d68: 046530b0     	mov	z16.d, z5.d
 41a3d6c: 046530a6     	mov	z6.d, z5.d
 41a3d70: 046530b1     	mov	z17.d, z5.d
 41a3d74: 046530b2     	mov	z18.d, z5.d
 41a3d78: 046530a7     	mov	z7.d, z5.d
 41a3d7c: 8b020063     	add	x3, x3, x2
 41a3d80: eb14007f     	cmp	x3, x20
 41a3d84: 54fffa6d     	b.le	0x41a3cd0 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x1b0>
 41a3d88: f94043f5     	ldr	x21, [sp, #0x80]
 41a3d8c: eb14003f     	cmp	x1, x20
 41a3d90: 540096ca     	b.ge	0x41a5068 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x1548>
 41a3d94: 9b012a62     	madd	x2, x19, x1, x10
 41a3d98: 25b8c000     	mov	z0.s, #0x0              // =0
 41a3d9c: 04603002     	mov	z2.d, z0.d
 41a3da0: 04603003     	mov	z3.d, z0.d
 41a3da4: 04603001     	mov	z1.d, z0.d
 41a3da8: a540a059     	ld1w	{ z25.s }, p0/z, [x2]
 41a3dac: a541a044     	ld1w	{ z4.s }, p0/z, [x2, #0x1, mul vl]
 41a3db0: 91000421     	add	x1, x1, #0x1
 41a3db4: 65990021     	fadd	z1.s, z1.s, z25.s
 41a3db8: 65840063     	fadd	z3.s, z3.s, z4.s
 41a3dbc: a542a059     	ld1w	{ z25.s }, p0/z, [x2, #0x2, mul vl]
 41a3dc0: a543a044     	ld1w	{ z4.s }, p0/z, [x2, #0x3, mul vl]
 41a3dc4: 65990042     	fadd	z2.s, z2.s, z25.s
 41a3dc8: 8b130042     	add	x2, x2, x19
 41a3dcc: 65840000     	fadd	z0.s, z0.s, z4.s
 41a3dd0: eb14003f     	cmp	x1, x20
 41a3dd4: 54fffea1     	b.ne	0x41a3da8 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x288>
 41a3dd8: bd4000c8     	ldr	s8, [x6]
 41a3ddc: 65870021     	fadd	z1.s, z1.s, z7.s
 41a3de0: 65900021     	fadd	z1.s, z1.s, z16.s
 41a3de4: 65960021     	fadd	z1.s, z1.s, z22.s
 41a3de8: 5e0c042a     	mov	s10, v1.s[1]
 41a3dec: 65910042     	fadd	z2.s, z2.s, z17.s
 41a3df0: 1e212908     	fadd	s8, s8, s1
 41a3df4: 65860000     	fadd	z0.s, z0.s, z6.s
 41a3df8: 5e14043b     	mov	s27, v1.s[2]
 41a3dfc: 65850000     	fadd	z0.s, z0.s, z5.s
 41a3e00: 5e1c0427     	mov	s7, v1.s[3]
 41a3e04: 0564203a     	mov	z26.s, z1.s[4]
 41a3e08: 056c2024     	mov	z4.s, z1.s[5]
 41a3e0c: 05742039     	mov	z25.s, z1.s[6]
 41a3e10: bd0000c8     	str	s8, [x6]
 41a3e14: 05a38421     	lastb	s1, p1, z1.s
 41a3e18: bc7568c9     	ldr	s9, [x6, x21]
 41a3e1c: 65920063     	fadd	z3.s, z3.s, z18.s
 41a3e20: 65940063     	fadd	z3.s, z3.s, z20.s
 41a3e24: 65980063     	fadd	z3.s, z3.s, z24.s
 41a3e28: 5e0c047d     	mov	s29, v3.s[1]
 41a3e2c: 05642076     	mov	z22.s, z3.s[4]
 41a3e30: 1e2a2929     	fadd	s9, s9, s10
 41a3e34: 056c2074     	mov	z20.s, z3.s[5]
 41a3e38: 5e14047c     	mov	s28, v3.s[2]
 41a3e3c: 05742072     	mov	z18.s, z3.s[6]
 41a3e40: 5e1c0478     	mov	s24, v3.s[3]
 41a3e44: 05a38470     	lastb	s16, p1, z3.s
 41a3e48: 65930042     	fadd	z2.s, z2.s, z19.s
 41a3e4c: 65970042     	fadd	z2.s, z2.s, z23.s
 41a3e50: bc3568c9     	str	s9, [x6, x21]
 41a3e54: 05642057     	mov	z23.s, z2.s[4]
 41a3e58: bc6c68d1     	ldr	s17, [x6, x12]
 41a3e5c: 056c2049     	mov	z9.s, z2.s[5]
 41a3e60: 5e0c0448     	mov	s8, v2.s[1]
 41a3e64: 0574204a     	mov	z10.s, z2.s[6]
 41a3e68: 5e14045f     	mov	s31, v2.s[2]
 41a3e6c: 65950000     	fadd	z0.s, z0.s, z21.s
 41a3e70: 1e3b2a25     	fadd	s5, s17, s27
 41a3e74: 05a3845b     	lastb	s27, p1, z2.s
 41a3e78: 5e1c045e     	mov	s30, v2.s[3]
 41a3e7c: 056c2006     	mov	z6.s, z0.s[5]
 41a3e80: 5e0c0415     	mov	s21, v0.s[1]
 41a3e84: 9100fe41     	add	x1, x18, #0x3f
 41a3e88: 5e140413     	mov	s19, v0.s[2]
 41a3e8c: 9102014a     	add	x10, x10, #0x80
 41a3e90: bc2c68c5     	str	s5, [x6, x12]
 41a3e94: 91008252     	add	x18, x18, #0x20
 41a3e98: 5e1c0411     	mov	s17, v0.s[3]
 41a3e9c: bc6d68c5     	ldr	s5, [x6, x13]
 41a3ea0: 1e2728a5     	fadd	s5, s5, s7
 41a3ea4: 05642007     	mov	z7.s, z0.s[4]
 41a3ea8: bc2d68c5     	str	s5, [x6, x13]
 41a3eac: bc7578c5     	ldr	s5, [x6, x21, lsl #2]
 41a3eb0: 1e3a28ba     	fadd	s26, s5, s26
 41a3eb4: 05742005     	mov	z5.s, z0.s[6]
 41a3eb8: bc3578da     	str	s26, [x6, x21, lsl #2]
 41a3ebc: bc6e68da     	ldr	s26, [x6, x14]
 41a3ec0: 1e242b5a     	fadd	s26, s26, s4
 41a3ec4: 05a38404     	lastb	s4, p1, z0.s
 41a3ec8: bc2e68da     	str	s26, [x6, x14]
 41a3ecc: bc76691a     	ldr	s26, [x8, x22]
 41a3ed0: 1e392b59     	fadd	s25, s26, s25
 41a3ed4: bc366919     	str	s25, [x8, x22]
 41a3ed8: bc7068d9     	ldr	s25, [x6, x16]
 41a3edc: 1e212b21     	fadd	s1, s25, s1
 41a3ee0: bc3068c1     	str	s1, [x6, x16]
 41a3ee4: bd400101     	ldr	s1, [x8]
 41a3ee8: 1e232821     	fadd	s1, s1, s3
 41a3eec: bd000101     	str	s1, [x8]
 41a3ef0: bc756901     	ldr	s1, [x8, x21]
 41a3ef4: 1e3d2821     	fadd	s1, s1, s29
 41a3ef8: bc356901     	str	s1, [x8, x21]
 41a3efc: bc6c6901     	ldr	s1, [x8, x12]
 41a3f00: 1e3c2821     	fadd	s1, s1, s28
 41a3f04: bc2c6901     	str	s1, [x8, x12]
 41a3f08: bc6d6901     	ldr	s1, [x8, x13]
 41a3f0c: 1e382821     	fadd	s1, s1, s24
 41a3f10: bc2d6901     	str	s1, [x8, x13]
 41a3f14: bc757901     	ldr	s1, [x8, x21, lsl #2]
 41a3f18: 1e362821     	fadd	s1, s1, s22
 41a3f1c: bc357901     	str	s1, [x8, x21, lsl #2]
 41a3f20: 8b170108     	add	x8, x8, x23
 41a3f24: bc7868a1     	ldr	s1, [x5, x24]
 41a3f28: 1e342821     	fadd	s1, s1, s20
 41a3f2c: bc3868a1     	str	s1, [x5, x24]
 41a3f30: bc7668a1     	ldr	s1, [x5, x22]
 41a3f34: 1e322821     	fadd	s1, s1, s18
 41a3f38: bc3668a1     	str	s1, [x5, x22]
 41a3f3c: bc7168c1     	ldr	s1, [x6, x17]
 41a3f40: 1e302821     	fadd	s1, s1, s16
 41a3f44: bc3168c1     	str	s1, [x6, x17]
 41a3f48: 8b1700c6     	add	x6, x6, x23
 41a3f4c: bd4000a1     	ldr	s1, [x5]
 41a3f50: 1e222821     	fadd	s1, s1, s2
 41a3f54: bd0000a1     	str	s1, [x5]
 41a3f58: bc7568a1     	ldr	s1, [x5, x21]
 41a3f5c: 1e282821     	fadd	s1, s1, s8
 41a3f60: bc3568a1     	str	s1, [x5, x21]
 41a3f64: bc6c68a1     	ldr	s1, [x5, x12]
 41a3f68: 1e3f2821     	fadd	s1, s1, s31
 41a3f6c: bc2c68a1     	str	s1, [x5, x12]
 41a3f70: bc6d68a1     	ldr	s1, [x5, x13]
 41a3f74: 1e3e2821     	fadd	s1, s1, s30
 41a3f78: bc2d68a1     	str	s1, [x5, x13]
 41a3f7c: bc7578a1     	ldr	s1, [x5, x21, lsl #2]
 41a3f80: 1e372821     	fadd	s1, s1, s23
 41a3f84: bc3578a1     	str	s1, [x5, x21, lsl #2]
 41a3f88: bc6e68a1     	ldr	s1, [x5, x14]
 41a3f8c: 1e292821     	fadd	s1, s1, s9
 41a3f90: bc2e68a1     	str	s1, [x5, x14]
 41a3f94: bc7868e1     	ldr	s1, [x7, x24]
 41a3f98: 1e2a2821     	fadd	s1, s1, s10
 41a3f9c: bc3868e1     	str	s1, [x7, x24]
 41a3fa0: bc7068a1     	ldr	s1, [x5, x16]
 41a3fa4: 1e3b2821     	fadd	s1, s1, s27
 41a3fa8: bc3068a1     	str	s1, [x5, x16]
 41a3fac: bc7968a1     	ldr	s1, [x5, x25]
 41a3fb0: 1e202820     	fadd	s0, s1, s0
 41a3fb4: bc3968a0     	str	s0, [x5, x25]
 41a3fb8: bd4000e0     	ldr	s0, [x7]
 41a3fbc: 1e352800     	fadd	s0, s0, s21
 41a3fc0: bd0000e0     	str	s0, [x7]
 41a3fc4: bc7568e0     	ldr	s0, [x7, x21]
 41a3fc8: 1e332800     	fadd	s0, s0, s19
 41a3fcc: bc3568e0     	str	s0, [x7, x21]
 41a3fd0: bc6c68e0     	ldr	s0, [x7, x12]
 41a3fd4: 1e312800     	fadd	s0, s0, s17
 41a3fd8: bc2c68e0     	str	s0, [x7, x12]
 41a3fdc: bc6d68e0     	ldr	s0, [x7, x13]
 41a3fe0: 1e272800     	fadd	s0, s0, s7
 41a3fe4: bc2d68e0     	str	s0, [x7, x13]
 41a3fe8: bc7578e0     	ldr	s0, [x7, x21, lsl #2]
 41a3fec: 1e262800     	fadd	s0, s0, s6
 41a3ff0: bc3578e0     	str	s0, [x7, x21, lsl #2]
 41a3ff4: bc6e68e0     	ldr	s0, [x7, x14]
 41a3ff8: 1e252800     	fadd	s0, s0, s5
 41a3ffc: bc2e68e0     	str	s0, [x7, x14]
 41a4000: 8b1700e7     	add	x7, x7, x23
 41a4004: bc7168a0     	ldr	s0, [x5, x17]
 41a4008: 1e242800     	fadd	s0, s0, s4
 41a400c: bc3168a0     	str	s0, [x5, x17]
 41a4010: 8b1700a5     	add	x5, x5, x23
 41a4014: eb04003f     	cmp	x1, x4
 41a4018: 54ffe1cb     	b.lt	0x41a3c50 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x130>
 41a401c: aa0003e1     	mov	x1, x0
 41a4020: d1008080     	sub	x0, x4, #0x20
 41a4024: f9404bef     	ldr	x15, [sp, #0x90]
 41a4028: d345fc00     	lsr	x0, x0, #5
 41a402c: 91000402     	add	x2, x0, #0x1
 41a4030: d37be800     	lsl	x0, x0, #5
 41a4034: 91009c00     	add	x0, x0, #0x27
 41a4038: d37be842     	lsl	x2, x2, #5
 41a403c: eb04001f     	cmp	x0, x4
 41a4040: 540081ea     	b.ge	0x41a507c <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x155c>
 41a4044: 8b150180     	add	x0, x12, x21
 41a4048: fd403bea     	ldr	d10, [sp, #0x70]
 41a404c: aa0903f7     	mov	x23, x9
 41a4050: d37ff800     	lsl	x0, x0, #1
 41a4054: f100029f     	cmp	x20, #0x0
 41a4058: 91000e8a     	add	x10, x20, #0x3
 41a405c: 9a94b14a     	csel	x10, x10, x20, lt
 41a4060: 52800816     	mov	w22, #0x40              // =64
 41a4064: 52800025     	mov	w5, #0x1                // =1
 41a4068: d37ffa67     	lsl	x7, x19, #1
 41a406c: 9342fd4a     	asr	x10, x10, #2
 41a4070: 8b1300e8     	add	x8, x7, x19
 41a4074: d1000543     	sub	x3, x10, #0x1
 41a4078: d37ef666     	lsl	x6, x19, #2
 41a407c: dac01063     	clz	x3, x3
 41a4080: d37ef55b     	lsl	x27, x10, #2
 41a4084: 4b0302d6     	sub	w22, w22, w3
 41a4088: 9b137d49     	mul	x9, x10, x19
 41a408c: 9b023ea3     	madd	x3, x21, x2, x15
 41a4090: 8b02082c     	add	x12, x1, x2, lsl #2
 41a4094: 93427eda     	sbfx	x26, x22, #2, #30
 41a4098: aa0203f8     	mov	x24, x2
 41a409c: d37ef529     	lsl	x9, x9, #2
 41a40a0: 2518e140     	ptrue	p0.b, vl32
 41a40a4: 1ada20a5     	lsl	w5, w5, w26
 41a40a8: 2518e401     	pfalse	p1.b
 41a40ac: 93407cbe     	sxtw	x30, w5
 41a40b0: d10007c5     	sub	x5, x30, #0x1
 41a40b4: a90817e9     	stp	x9, x5, [sp, #0x80]
 41a40b8: aa0f03e5     	mov	x5, x15
 41a40bc: f1002e9f     	cmp	x20, #0xb
 41a40c0: 54007ecd     	b.le	0x41a5098 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x1578>
 41a40c4: f94047e9     	ldr	x9, [sp, #0x88]
 41a40c8: 710052df     	cmp	w22, #0x14
 41a40cc: d280020f     	mov	x15, #0x10              // =16
 41a40d0: 9a8fa3cf     	csel	x15, x30, x15, ge
 41a40d4: d280008b     	mov	x11, #0x4               // =4
 41a40d8: 52800092     	mov	w18, #0x4               // =4
 41a40dc: d28001f1     	mov	x17, #0xf               // =15
 41a40e0: 9a8ba34b     	csel	x11, x26, x11, ge
 41a40e4: 1a92a352     	csel	w18, w26, w18, ge
 41a40e8: 9a91a131     	csel	x17, x9, x17, ge
 41a40ec: eb0f015f     	cmp	x10, x15
 41a40f0: 5400838b     	b.lt	0x41a5160 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x1640>
 41a40f4: d37ff96b     	lsl	x11, x11, #1
 41a40f8: aa0f03e9     	mov	x9, x15
 41a40fc: 9ad22232     	lsl	x18, x17, x18
 41a4100: a9090ff5     	stp	x21, x3, [sp, #0x90]
 41a4104: 9acb2231     	lsl	x17, x17, x11
 41a4108: 25b8c007     	mov	z7.s, #0x0              // =0
 41a410c: d280000b     	mov	x11, #0x0               // =0
 41a4110: f90053fb     	str	x27, [sp, #0xa0]
 41a4114: 046730f6     	mov	z22.d, z7.d
 41a4118: 046730f8     	mov	z24.d, z7.d
 41a411c: 046730f7     	mov	z23.d, z7.d
 41a4120: 046730e5     	mov	z5.d, z7.d
 41a4124: 046730f4     	mov	z20.d, z7.d
 41a4128: 046730f3     	mov	z19.d, z7.d
 41a412c: 046730f5     	mov	z21.d, z7.d
 41a4130: 046730e6     	mov	z6.d, z7.d
 41a4134: 046730f0     	mov	z16.d, z7.d
 41a4138: 046730f2     	mov	z18.d, z7.d
 41a413c: 046730f1     	mov	z17.d, z7.d
 41a4140: 9b0b30c3     	madd	x3, x6, x11, x12
 41a4144: aa0b03f5     	mov	x21, x11
 41a4148: 25b8c000     	mov	z0.s, #0x0              // =0
 41a414c: 04603003     	mov	z3.d, z0.d
 41a4150: 04603002     	mov	z2.d, z0.d
 41a4154: 04603001     	mov	z1.d, z0.d
 41a4158: 8b13007b     	add	x27, x3, x19
 41a415c: a540a364     	ld1w	{ z4.s }, p0/z, [x27]
 41a4160: 910006b5     	add	x21, x21, #0x1
 41a4164: 8b07007b     	add	x27, x3, x7
 41a4168: 65840042     	fadd	z2.s, z2.s, z4.s
 41a416c: a540a364     	ld1w	{ z4.s }, p0/z, [x27]
 41a4170: a540a068     	ld1w	{ z8.s }, p0/z, [x3]
 41a4174: 8b08007b     	add	x27, x3, x8
 41a4178: 65840063     	fadd	z3.s, z3.s, z4.s
 41a417c: 8b060063     	add	x3, x3, x6
 41a4180: a540a364     	ld1w	{ z4.s }, p0/z, [x27]
 41a4184: 65880021     	fadd	z1.s, z1.s, z8.s
 41a4188: 65840000     	fadd	z0.s, z0.s, z4.s
 41a418c: eb15013f     	cmp	x9, x21
 41a4190: 54fffe41     	b.ne	0x41a4158 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x638>
 41a4194: 8b0f016b     	add	x11, x11, x15
 41a4198: 65810231     	fadd	z17.s, z17.s, z1.s
 41a419c: 65820252     	fadd	z18.s, z18.s, z2.s
 41a41a0: 65830210     	fadd	z16.s, z16.s, z3.s
 41a41a4: 658000c6     	fadd	z6.s, z6.s, z0.s
 41a41a8: ea0b025f     	tst	x18, x11
 41a41ac: 54000261     	b.ne	0x41a41f8 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x6d8>
 41a41b0: 659102b5     	fadd	z21.s, z21.s, z17.s
 41a41b4: 65920273     	fadd	z19.s, z19.s, z18.s
 41a41b8: 65900294     	fadd	z20.s, z20.s, z16.s
 41a41bc: 658600a5     	fadd	z5.s, z5.s, z6.s
 41a41c0: ea0b023f     	tst	x17, x11
 41a41c4: 54007601     	b.ne	0x41a5084 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x1564>
 41a41c8: 658500e7     	fadd	z7.s, z7.s, z5.s
 41a41cc: 659502f7     	fadd	z23.s, z23.s, z21.s
 41a41d0: 25b8c005     	mov	z5.s, #0x0              // =0
 41a41d4: 65930318     	fadd	z24.s, z24.s, z19.s
 41a41d8: 659402d6     	fadd	z22.s, z22.s, z20.s
 41a41dc: 046530b3     	mov	z19.d, z5.d
 41a41e0: 046530b4     	mov	z20.d, z5.d
 41a41e4: 046530b5     	mov	z21.d, z5.d
 41a41e8: 046530a6     	mov	z6.d, z5.d
 41a41ec: 046530b0     	mov	z16.d, z5.d
 41a41f0: 046530b2     	mov	z18.d, z5.d
 41a41f4: 046530b1     	mov	z17.d, z5.d
 41a41f8: 8b0f0129     	add	x9, x9, x15
 41a41fc: eb0a013f     	cmp	x9, x10
 41a4200: 54fffa0d     	b.le	0x41a4140 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x620>
 41a4204: a9490ff5     	ldp	x21, x3, [sp, #0x90]
 41a4208: f94053fb     	ldr	x27, [sp, #0xa0]
 41a420c: eb0b015f     	cmp	x10, x11
 41a4210: 540076ed     	b.le	0x41a50ec <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x15cc>
 41a4214: 9b0b30c9     	madd	x9, x6, x11, x12
 41a4218: 25b8c001     	mov	z1.s, #0x0              // =0
 41a421c: 04613022     	mov	z2.d, z1.d
 41a4220: 04613023     	mov	z3.d, z1.d
 41a4224: 04613020     	mov	z0.d, z1.d
 41a4228: 8b13012f     	add	x15, x9, x19
 41a422c: a540a1e4     	ld1w	{ z4.s }, p0/z, [x15]
 41a4230: 9100056b     	add	x11, x11, #0x1
 41a4234: 8b07012f     	add	x15, x9, x7
 41a4238: 65840063     	fadd	z3.s, z3.s, z4.s
 41a423c: a540a1e4     	ld1w	{ z4.s }, p0/z, [x15]
 41a4240: a540a139     	ld1w	{ z25.s }, p0/z, [x9]
 41a4244: 8b08012f     	add	x15, x9, x8
 41a4248: 65840042     	fadd	z2.s, z2.s, z4.s
 41a424c: 8b060129     	add	x9, x9, x6
 41a4250: a540a1e4     	ld1w	{ z4.s }, p0/z, [x15]
 41a4254: 65990000     	fadd	z0.s, z0.s, z25.s
 41a4258: 65840021     	fadd	z1.s, z1.s, z4.s
 41a425c: eb0b015f     	cmp	x10, x11
 41a4260: 54fffe41     	b.ne	0x41a4228 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x708>
 41a4264: 65910000     	fadd	z0.s, z0.s, z17.s
 41a4268: 65920063     	fadd	z3.s, z3.s, z18.s
 41a426c: 65950000     	fadd	z0.s, z0.s, z21.s
 41a4270: 65930063     	fadd	z3.s, z3.s, z19.s
 41a4274: 65900042     	fadd	z2.s, z2.s, z16.s
 41a4278: 65860021     	fadd	z1.s, z1.s, z6.s
 41a427c: 65940042     	fadd	z2.s, z2.s, z20.s
 41a4280: 65850021     	fadd	z1.s, z1.s, z5.s
 41a4284: 65970000     	fadd	z0.s, z0.s, z23.s
 41a4288: 65980063     	fadd	z3.s, z3.s, z24.s
 41a428c: 65960042     	fadd	z2.s, z2.s, z22.s
 41a4290: 65870021     	fadd	z1.s, z1.s, z7.s
 41a4294: eb14037f     	cmp	x27, x20
 41a4298: 5400014a     	b.ge	0x41a42c0 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x7a0>
 41a429c: f94043e9     	ldr	x9, [sp, #0x80]
 41a42a0: 8b0c012b     	add	x11, x9, x12
 41a42a4: aa1b03e9     	mov	x9, x27
 41a42a8: 91000529     	add	x9, x9, #0x1
 41a42ac: a540a164     	ld1w	{ z4.s }, p0/z, [x11]
 41a42b0: 8b13016b     	add	x11, x11, x19
 41a42b4: 65840000     	fadd	z0.s, z0.s, z4.s
 41a42b8: eb14013f     	cmp	x9, x20
 41a42bc: 54ffff61     	b.ne	0x41a42a8 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x788>
 41a42c0: bd400064     	ldr	s4, [x3]
 41a42c4: 65830000     	fadd	z0.s, z0.s, z3.s
 41a42c8: 65820000     	fadd	z0.s, z0.s, z2.s
 41a42cc: 65810000     	fadd	z0.s, z0.s, z1.s
 41a42d0: 5e0c0407     	mov	s7, v0.s[1]
 41a42d4: 056c2003     	mov	z3.s, z0.s[5]
 41a42d8: 1e202881     	fadd	s1, s4, s0
 41a42dc: 05642004     	mov	z4.s, z0.s[4]
 41a42e0: 5e140406     	mov	s6, v0.s[2]
 41a42e4: 05742002     	mov	z2.s, z0.s[6]
 41a42e8: 5e1c0405     	mov	s5, v0.s[3]
 41a42ec: 05a38400     	lastb	s0, p1, z0.s
 41a42f0: 91003f09     	add	x9, x24, #0xf
 41a42f4: 9100818c     	add	x12, x12, #0x20
 41a42f8: bd000061     	str	s1, [x3]
 41a42fc: 91002318     	add	x24, x24, #0x8
 41a4300: bc756861     	ldr	s1, [x3, x21]
 41a4304: 1e272821     	fadd	s1, s1, s7
 41a4308: bc356861     	str	s1, [x3, x21]
 41a430c: bc7c6861     	ldr	s1, [x3, x28]
 41a4310: 1e262821     	fadd	s1, s1, s6
 41a4314: bc3c6861     	str	s1, [x3, x28]
 41a4318: bc6d6861     	ldr	s1, [x3, x13]
 41a431c: 1e252821     	fadd	s1, s1, s5
 41a4320: bc2d6861     	str	s1, [x3, x13]
 41a4324: bc776861     	ldr	s1, [x3, x23]
 41a4328: 1e242821     	fadd	s1, s1, s4
 41a432c: bc376861     	str	s1, [x3, x23]
 41a4330: bc6e6861     	ldr	s1, [x3, x14]
 41a4334: 1e232821     	fadd	s1, s1, s3
 41a4338: bc2e6861     	str	s1, [x3, x14]
 41a433c: bc606861     	ldr	s1, [x3, x0]
 41a4340: 1e222821     	fadd	s1, s1, s2
 41a4344: bc206861     	str	s1, [x3, x0]
 41a4348: bc706861     	ldr	s1, [x3, x16]
 41a434c: 1e202820     	fadd	s0, s1, s0
 41a4350: bc306860     	str	s0, [x3, x16]
 41a4354: 8b190063     	add	x3, x3, x25
 41a4358: eb04013f     	cmp	x9, x4
 41a435c: 54ffeb0b     	b.lt	0x41a40bc <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x59c>
 41a4360: d1002080     	sub	x0, x4, #0x8
 41a4364: 91001c43     	add	x3, x2, #0x7
 41a4368: cb020000     	sub	x0, x0, x2
 41a436c: eb03009f     	cmp	x4, x3
 41a4370: 927df000     	and	x0, x0, #0xfffffffffffffff8
 41a4374: 91002042     	add	x2, x2, #0x8
 41a4378: 9a9fc000     	csel	x0, x0, xzr, gt
 41a437c: aa0503ef     	mov	x15, x5
 41a4380: 8b020002     	add	x2, x0, x2
 41a4384: eb04005f     	cmp	x2, x4
 41a4388: 540015aa     	b.ge	0x41a463c <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0xb1c>
 41a438c: f100029f     	cmp	x20, #0x0
 41a4390: 91000e83     	add	x3, x20, #0x3
 41a4394: 9a94b063     	csel	x3, x3, x20, lt
 41a4398: eb1403e6     	negs	x6, x20
 41a439c: 92400680     	and	x0, x20, #0x3
 41a43a0: 924004c6     	and	x6, x6, #0x3
 41a43a4: da864406     	csneg	x6, x0, x6, mi
 41a43a8: 927ef46a     	and	x10, x3, #0xfffffffffffffffc
 41a43ac: d10004cb     	sub	x11, x6, #0x1
 41a43b0: 927df0db     	and	x27, x6, #0xfffffffffffffff8
 41a43b4: 8b0a037b     	add	x27, x27, x10
 41a43b8: 9342fc63     	asr	x3, x3, #2
 41a43bc: f100197f     	cmp	x11, #0x6
 41a43c0: 8b040824     	add	x4, x1, x4, lsl #2
 41a43c4: 9a9b915b     	csel	x27, x10, x27, ls
 41a43c8: a908d7e4     	stp	x4, x21, [sp, #0x88]
 41a43cc: 91001760     	add	x0, x27, #0x5
 41a43d0: 91001b65     	add	x5, x27, #0x6
 41a43d4: 9b130869     	madd	x9, x3, x19, x2
 41a43d8: 91000f6d     	add	x13, x27, #0x3
 41a43dc: a90f17e0     	stp	x0, x5, [sp, #0xf0]
 41a43e0: 9b137c00     	mul	x0, x0, x19
 41a43e4: 91000b6c     	add	x12, x27, #0x2
 41a43e8: 9100137e     	add	x30, x27, #0x4
 41a43ec: 8b090837     	add	x23, x1, x9, lsl #2
 41a43f0: f90077e0     	str	x0, [sp, #0xe8]
 41a43f4: 8b020820     	add	x0, x1, x2, lsl #2
 41a43f8: 9b137ca1     	mul	x1, x5, x19
 41a43fc: 9b137da4     	mul	x4, x13, x19
 41a4400: f9008be1     	str	x1, [sp, #0x110]
 41a4404: 9b137f61     	mul	x1, x27, x19
 41a4408: d37ffa79     	lsl	x25, x19, #1
 41a440c: d37df276     	lsl	x22, x19, #3
 41a4410: d343fcda     	lsr	x26, x6, #3
 41a4414: f9005be1     	str	x1, [sp, #0xb0]
 41a4418: 924008c1     	and	x1, x6, #0x7
 41a441c: f9006fe4     	str	x4, [sp, #0xd8]
 41a4420: 91000764     	add	x4, x27, #0x1
 41a4424: 9b134f7b     	madd	x27, x27, x19, x19
 41a4428: 8b130338     	add	x24, x25, x19
 41a442c: 9b137d87     	mul	x7, x12, x19
 41a4430: f9005fe4     	str	x4, [sp, #0xb8]
 41a4434: 9b023ebc     	madd	x28, x21, x2, x15
 41a4438: aa1603f5     	mov	x21, x22
 41a443c: 9b137fc4     	mul	x4, x30, x19
 41a4440: aa1303f6     	mov	x22, x19
 41a4444: f90063e1     	str	x1, [sp, #0xc0]
 41a4448: d37ef661     	lsl	x1, x19, #2
 41a444c: aa1903f3     	mov	x19, x25
 41a4450: aa0003f9     	mov	x25, x0
 41a4454: aa1a03e0     	mov	x0, x26
 41a4458: aa1703fa     	mov	x26, x23
 41a445c: aa0003f7     	mov	x23, x0
 41a4460: a909abe3     	stp	x3, x10, [sp, #0x98]
 41a4464: aa1403ea     	mov	x10, x20
 41a4468: aa1803f4     	mov	x20, x24
 41a446c: aa1b03f8     	mov	x24, x27
 41a4470: aa0103fb     	mov	x27, x1
 41a4474: f90057eb     	str	x11, [sp, #0xa8]
 41a4478: a90c9fec     	stp	x12, x7, [sp, #0xc8]
 41a447c: f90073e4     	str	x4, [sp, #0xe0]
 41a4480: a9107bed     	stp	x13, x30, [sp, #0x100]
 41a4484: aa1903e0     	mov	x0, x25
 41a4488: f9404fe3     	ldr	x3, [sp, #0x98]
 41a448c: aa1603e2     	mov	x2, x22
 41a4490: aa1b03e1     	mov	x1, x27
 41a4494: f90043ea     	str	x10, [sp, #0x80]
 41a4498: 97ff503a     	bl	0x4178580 <_ZN2at6native12_GLOBAL__N_113multi_row_sumIfLl4ENS1_14CastLoadPolicyIffEEEESt5arrayIT_XT0_EEPKclll>
 41a449c: 1e260003     	fmov	w3, s0
 41a44a0: 1e260024     	fmov	w4, s1
 41a44a4: d2800010     	mov	x16, #0x0               // =0
 41a44a8: 1e260045     	fmov	w5, s2
 41a44ac: d280000f     	mov	x15, #0x0               // =0
 41a44b0: f94043ea     	ldr	x10, [sp, #0x80]
 41a44b4: b3407c70     	bfxil	x16, x3, #0, #32
 41a44b8: 1e260063     	fmov	w3, s3
 41a44bc: b3607c90     	bfi	x16, x4, #32, #32
 41a44c0: b3407caf     	bfxil	x15, x5, #0, #32
 41a44c4: 53007e00     	lsr	w0, w16, #0
 41a44c8: 9e670001     	fmov	d1, x0
 41a44cc: f94053e0     	ldr	x0, [sp, #0xa0]
 41a44d0: b3607c6f     	bfi	x15, x3, #32, #32
 41a44d4: eb0a001f     	cmp	x0, x10
 41a44d8: 540008ca     	b.ge	0x41a45f0 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0xad0>
 41a44dc: f94057e0     	ldr	x0, [sp, #0xa8]
 41a44e0: f100181f     	cmp	x0, #0x6
 41a44e4: 540003a9     	b.ls	0x41a4558 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0xa38>
 41a44e8: 8b1b0344     	add	x4, x26, x27
 41a44ec: aa1a03e3     	mov	x3, x26
 41a44f0: d2800005     	mov	x5, #0x0                // =0
 41a44f4: 2518e140     	ptrue	p0.b, vl32
 41a44f8: bc736884     	ldr	s4, [x4, x19]
 41a44fc: 910004a5     	add	x5, x5, #0x1
 41a4500: bc766883     	ldr	s3, [x4, x22]
 41a4504: 8b140080     	add	x0, x4, x20
 41a4508: bd400082     	ldr	s2, [x4]
 41a450c: 8540c000     	ld1rw	{ z0.s }, p0/z, [x0]
 41a4510: bc746865     	ldr	s5, [x3, x20]
 41a4514: 05b43880     	insr	z0.s, s4
 41a4518: bc736864     	ldr	s4, [x3, x19]
 41a451c: 05b43860     	insr	z0.s, s3
 41a4520: bc766863     	ldr	s3, [x3, x22]
 41a4524: 05b43840     	insr	z0.s, s2
 41a4528: bd400062     	ldr	s2, [x3]
 41a452c: 05b438a0     	insr	z0.s, s5
 41a4530: 8b150084     	add	x4, x4, x21
 41a4534: 05b43880     	insr	z0.s, s4
 41a4538: 8b150063     	add	x3, x3, x21
 41a453c: 05b43860     	insr	z0.s, s3
 41a4540: 05b43840     	insr	z0.s, s2
 41a4544: 65982001     	fadda	s1, p0, s1, z0.s
 41a4548: eb1700bf     	cmp	x5, x23
 41a454c: 54fffd61     	b.ne	0x41a44f8 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x9d8>
 41a4550: f94063e0     	ldr	x0, [sp, #0xc0]
 41a4554: b40004e0     	cbz	x0, 0x41a45f0 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0xad0>
 41a4558: f9405be0     	ldr	x0, [sp, #0xb0]
 41a455c: bc606b20     	ldr	s0, [x25, x0]
 41a4560: f9405fe0     	ldr	x0, [sp, #0xb8]
 41a4564: 1e202821     	fadd	s1, s1, s0
 41a4568: eb0a001f     	cmp	x0, x10
 41a456c: 5400042a     	b.ge	0x41a45f0 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0xad0>
 41a4570: bc786b20     	ldr	s0, [x25, x24]
 41a4574: f94067e0     	ldr	x0, [sp, #0xc8]
 41a4578: 1e202821     	fadd	s1, s1, s0
 41a457c: eb0a001f     	cmp	x0, x10
 41a4580: 5400038a     	b.ge	0x41a45f0 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0xad0>
 41a4584: f9406be0     	ldr	x0, [sp, #0xd0]
 41a4588: bc606b20     	ldr	s0, [x25, x0]
 41a458c: f94083e0     	ldr	x0, [sp, #0x100]
 41a4590: 1e202821     	fadd	s1, s1, s0
 41a4594: eb00015f     	cmp	x10, x0
 41a4598: 540002cd     	b.le	0x41a45f0 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0xad0>
 41a459c: f9406fe0     	ldr	x0, [sp, #0xd8]
 41a45a0: bc606b20     	ldr	s0, [x25, x0]
 41a45a4: f94087e0     	ldr	x0, [sp, #0x108]
 41a45a8: 1e202821     	fadd	s1, s1, s0
 41a45ac: eb00015f     	cmp	x10, x0
 41a45b0: 5400020d     	b.le	0x41a45f0 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0xad0>
 41a45b4: f94073e0     	ldr	x0, [sp, #0xe0]
 41a45b8: bc606b20     	ldr	s0, [x25, x0]
 41a45bc: f9407be0     	ldr	x0, [sp, #0xf0]
 41a45c0: 1e202821     	fadd	s1, s1, s0
 41a45c4: eb00015f     	cmp	x10, x0
 41a45c8: 5400014d     	b.le	0x41a45f0 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0xad0>
 41a45cc: f94077e0     	ldr	x0, [sp, #0xe8]
 41a45d0: bc606b20     	ldr	s0, [x25, x0]
 41a45d4: f9407fe0     	ldr	x0, [sp, #0xf8]
 41a45d8: 1e202821     	fadd	s1, s1, s0
 41a45dc: eb00015f     	cmp	x10, x0
 41a45e0: 5400008d     	b.le	0x41a45f0 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0xad0>
 41a45e4: f9408be0     	ldr	x0, [sp, #0x110]
 41a45e8: bc606b20     	ldr	s0, [x25, x0]
 41a45ec: 1e202821     	fadd	s1, s1, s0
 41a45f0: 9e670200     	fmov	d0, x16
 41a45f4: 93407de0     	sxtw	x0, w15
 41a45f8: 9e6701e2     	fmov	d2, x15
 41a45fc: 9e670004     	fmov	d4, x0
 41a4600: 7f600400     	ushr	d0, d0, #0x20
 41a4604: bd400383     	ldr	s3, [x28]
 41a4608: 7f600442     	ushr	d2, d2, #0x20
 41a460c: 91001339     	add	x25, x25, #0x4
 41a4610: f9404be0     	ldr	x0, [sp, #0x90]
 41a4614: 9100135a     	add	x26, x26, #0x4
 41a4618: 1e202820     	fadd	s0, s1, s0
 41a461c: 1e242800     	fadd	s0, s0, s4
 41a4620: 1e222800     	fadd	s0, s0, s2
 41a4624: 1e202860     	fadd	s0, s3, s0
 41a4628: bd000380     	str	s0, [x28]
 41a462c: 8b00039c     	add	x28, x28, x0
 41a4630: f94047e0     	ldr	x0, [sp, #0x88]
 41a4634: eb19001f     	cmp	x0, x25
 41a4638: 54fff261     	b.ne	0x41a4484 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x964>
 41a463c: a9446bf9     	ldp	x25, x26, [sp, #0x40]
 41a4640: a94573fb     	ldp	x27, x28, [sp, #0x50]
 41a4644: 6d4627e8     	ldp	d8, d9, [sp, #0x60]
 41a4648: 17fffd50     	b	0x41a3b88 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x68>
 41a464c: f100009f     	cmp	x4, #0x0
 41a4650: 54ffa9cd     	b.le	0x41a3b88 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x68>
 41a4654: a9400c21     	ldp	x1, x3, [x1]
 41a4658: d2800005     	mov	x5, #0x0                // =0
 41a465c: aa0103e7     	mov	x7, x1
 41a4660: aa0303e6     	mov	x6, x3
 41a4664: aa0603e9     	mov	x9, x6
 41a4668: aa0703e2     	mov	x2, x7
 41a466c: d2800008     	mov	x8, #0x0                // =0
 41a4670: f100029f     	cmp	x20, #0x0
 41a4674: 5400014d     	b.le	0x41a469c <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0xb7c>
 41a4678: bd400040     	ldr	s0, [x2]
 41a467c: 91000508     	add	x8, x8, #0x1
 41a4680: bd400121     	ldr	s1, [x9]
 41a4684: 8b130129     	add	x9, x9, x19
 41a4688: 1e212800     	fadd	s0, s0, s1
 41a468c: bd000040     	str	s0, [x2]
 41a4690: 8b000042     	add	x2, x2, x0
 41a4694: eb08029f     	cmp	x20, x8
 41a4698: 54ffff01     	b.ne	0x41a4678 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0xb58>
 41a469c: 910004a5     	add	x5, x5, #0x1
 41a46a0: 8b0a00c6     	add	x6, x6, x10
 41a46a4: 8b1500e7     	add	x7, x7, x21
 41a46a8: eb0400bf     	cmp	x5, x4
 41a46ac: 54fffdc1     	b.ne	0x41a4664 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0xb44>
 41a46b0: 9b1504a1     	madd	x1, x5, x21, x1
 41a46b4: 9b0a0ca5     	madd	x5, x5, x10, x3
 41a46b8: a9001701     	stp	x1, x5, [x24]
 41a46bc: 17fffd33     	b	0x41a3b88 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x68>
 41a46c0: a9046bf9     	stp	x25, x26, [sp, #0x40]
 41a46c4: a90573fb     	stp	x27, x28, [sp, #0x50]
 41a46c8: f1000c9f     	cmp	x4, #0x3
 41a46cc: 5400502d     	b.le	0x41a50d0 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x15b0>
 41a46d0: a9407319     	ldp	x25, x28, [x24]
 41a46d4: d1001080     	sub	x0, x4, #0x4
 41a46d8: 927ef416     	and	x22, x0, #0xfffffffffffffffc
 41a46dc: d280001b     	mov	x27, #0x0               // =0
 41a46e0: 910012d6     	add	x22, x22, #0x4
 41a46e4: d37ef6b7     	lsl	x23, x21, #2
 41a46e8: a90913f8     	stp	x24, x4, [sp, #0x90]
 41a46ec: aa1b03f8     	mov	x24, x27
 41a46f0: aa1603fb     	mov	x27, x22
 41a46f4: 8b15073a     	add	x26, x25, x21, lsl #1
 41a46f8: aa0a03f6     	mov	x22, x10
 41a46fc: d37ef541     	lsl	x1, x10, #2
 41a4700: a90803e1     	stp	x1, x0, [sp, #0x80]
 41a4704: d503201f     	nop
 41a4708: aa1403e3     	mov	x3, x20
 41a470c: aa1c03e0     	mov	x0, x28
 41a4710: aa1603e2     	mov	x2, x22
 41a4714: aa1303e1     	mov	x1, x19
 41a4718: 97ff4f9a     	bl	0x4178580 <_ZN2at6native12_GLOBAL__N_113multi_row_sumIfLl4ENS1_14CastLoadPolicyIffEEEESt5arrayIT_XT0_EEPKclll>
 41a471c: 1e260003     	fmov	w3, s0
 41a4720: 1e260025     	fmov	w5, s1
 41a4724: d2800002     	mov	x2, #0x0                // =0
 41a4728: bd400324     	ldr	s4, [x25]
 41a472c: f94043e0     	ldr	x0, [sp, #0x80]
 41a4730: 1e260046     	fmov	w6, s2
 41a4734: b3407c62     	bfxil	x2, x3, #0, #32
 41a4738: 1e260063     	fmov	w3, s3
 41a473c: 8b00039c     	add	x28, x28, x0
 41a4740: d2800001     	mov	x1, #0x0                // =0
 41a4744: b3607ca2     	bfi	x2, x5, #32, #32
 41a4748: 9e670040     	fmov	d0, x2
 41a474c: b3407cc1     	bfxil	x1, x6, #0, #32
 41a4750: 91001318     	add	x24, x24, #0x4
 41a4754: 93407c40     	sxtw	x0, w2
 41a4758: 9e670002     	fmov	d2, x0
 41a475c: 7f600401     	ushr	d1, d0, #0x20
 41a4760: b3607c61     	bfi	x1, x3, #32, #32
 41a4764: 1e222884     	fadd	s4, s4, s2
 41a4768: 9e670020     	fmov	d0, x1
 41a476c: 93407c20     	sxtw	x0, w1
 41a4770: 9e670003     	fmov	d3, x0
 41a4774: 7f600400     	ushr	d0, d0, #0x20
 41a4778: bd000324     	str	s4, [x25]
 41a477c: bc756b22     	ldr	s2, [x25, x21]
 41a4780: 1e212841     	fadd	s1, s2, s1
 41a4784: bc356b21     	str	s1, [x25, x21]
 41a4788: 8b170339     	add	x25, x25, x23
 41a478c: bd400341     	ldr	s1, [x26]
 41a4790: 1e232821     	fadd	s1, s1, s3
 41a4794: bd000341     	str	s1, [x26]
 41a4798: bc756b41     	ldr	s1, [x26, x21]
 41a479c: 1e202820     	fadd	s0, s1, s0
 41a47a0: bc356b40     	str	s0, [x26, x21]
 41a47a4: 8b17035a     	add	x26, x26, x23
 41a47a8: eb1b031f     	cmp	x24, x27
 41a47ac: 54fffae1     	b.ne	0x41a4708 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0xbe8>
 41a47b0: a948e3e0     	ldp	x0, x24, [sp, #0x88]
 41a47b4: aa1603ea     	mov	x10, x22
 41a47b8: f9404fe4     	ldr	x4, [sp, #0x98]
 41a47bc: 927ef400     	and	x0, x0, #0xfffffffffffffffc
 41a47c0: 91001019     	add	x25, x0, #0x4
 41a47c4: eb19009f     	cmp	x4, x25
 41a47c8: 5400166d     	b.le	0x41a4a94 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0xf74>
 41a47cc: f100029f     	cmp	x20, #0x0
 41a47d0: 91000e83     	add	x3, x20, #0x3
 41a47d4: 9a94b063     	csel	x3, x3, x20, lt
 41a47d8: eb1403e0     	negs	x0, x20
 41a47dc: 92400681     	and	x1, x20, #0x3
 41a47e0: 92400400     	and	x0, x0, #0x3
 41a47e4: da804420     	csneg	x0, x1, x0, mi
 41a47e8: 927ef470     	and	x16, x3, #0xfffffffffffffffc
 41a47ec: a940370e     	ldp	x14, x13, [x24]
 41a47f0: d1000412     	sub	x18, x0, #0x1
 41a47f4: 927df016     	and	x22, x0, #0xfffffffffffffff8
 41a47f8: d37ef661     	lsl	x1, x19, #2
 41a47fc: 9342fc63     	asr	x3, x3, #2
 41a4800: f1001a5f     	cmp	x18, #0x6
 41a4804: 8b1002d6     	add	x22, x22, x16
 41a4808: d343fc1b     	lsr	x27, x0, #3
 41a480c: 9a969216     	csel	x22, x16, x22, ls
 41a4810: 92400800     	and	x0, x0, #0x7
 41a4814: 91000ec2     	add	x2, x22, #0x3
 41a4818: 910016c6     	add	x6, x22, #0x5
 41a481c: 9b017c71     	mul	x17, x3, x1
 41a4820: 91000ade     	add	x30, x22, #0x2
 41a4824: 910012c5     	add	x5, x22, #0x4
 41a4828: 91001ac7     	add	x7, x22, #0x6
 41a482c: a9082be1     	stp	x1, x10, [sp, #0x80]
 41a4830: 9b194541     	madd	x1, x10, x25, x17
 41a4834: 9b193ab8     	madd	x24, x21, x25, x14
 41a4838: a90ccbe0     	stp	x0, x18, [sp, #0xc8]
 41a483c: 9b167e60     	mul	x0, x19, x22
 41a4840: d37ffa7c     	lsl	x28, x19, #1
 41a4844: f9005fe0     	str	x0, [sp, #0xb8]
 41a4848: 9b134ec0     	madd	x0, x22, x19, x19
 41a484c: a90f0be5     	stp	x5, x2, [sp, #0xf0]
 41a4850: 9b027e62     	mul	x2, x19, x2
 41a4854: 8b130397     	add	x23, x28, x19
 41a4858: d37df27a     	lsl	x26, x19, #3
 41a485c: 8b0101ad     	add	x13, x13, x1
 41a4860: 9b137cc1     	mul	x1, x6, x19
 41a4864: f9006fe0     	str	x0, [sp, #0xd8]
 41a4868: aa1b03e0     	mov	x0, x27
 41a486c: f90077e2     	str	x2, [sp, #0xe8]
 41a4870: 910006c2     	add	x2, x22, #0x1
 41a4874: 9b1e7e68     	mul	x8, x19, x30
 41a4878: aa1403f6     	mov	x22, x20
 41a487c: aa1703fb     	mov	x27, x23
 41a4880: aa1c03f4     	mov	x20, x28
 41a4884: aa1903f7     	mov	x23, x25
 41a4888: aa1303fc     	mov	x28, x19
 41a488c: aa0003f9     	mov	x25, x0
 41a4890: a9090ff5     	stp	x21, x3, [sp, #0x90]
 41a4894: aa0d03f5     	mov	x21, x13
 41a4898: f90063e2     	str	x2, [sp, #0xc0]
 41a489c: 9b137ca2     	mul	x2, x5, x19
 41a48a0: f9008be1     	str	x1, [sp, #0x110]
 41a48a4: 9b137ce1     	mul	x1, x7, x19
 41a48a8: aa1803f3     	mov	x19, x24
 41a48ac: aa1a03f8     	mov	x24, x26
 41a48b0: a90a47f0     	stp	x16, x17, [sp, #0xa0]
 41a48b4: f9005be4     	str	x4, [sp, #0xb0]
 41a48b8: f90073fe     	str	x30, [sp, #0xe0]
 41a48bc: f90083e8     	str	x8, [sp, #0x100]
 41a48c0: f90087e2     	str	x2, [sp, #0x108]
 41a48c4: f9008fe1     	str	x1, [sp, #0x118]
 41a48c8: a9121be7     	stp	x7, x6, [sp, #0x120]
 41a48cc: aa1c03e2     	mov	x2, x28
 41a48d0: f94043e1     	ldr	x1, [sp, #0x80]
 41a48d4: f9404fe3     	ldr	x3, [sp, #0x98]
 41a48d8: f94057e0     	ldr	x0, [sp, #0xa8]
 41a48dc: cb0002ba     	sub	x26, x21, x0
 41a48e0: aa1a03e0     	mov	x0, x26
 41a48e4: 97ff4f27     	bl	0x4178580 <_ZN2at6native12_GLOBAL__N_113multi_row_sumIfLl4ENS1_14CastLoadPolicyIffEEEESt5arrayIT_XT0_EEPKclll>
 41a48e8: 1e260001     	fmov	w1, s0
 41a48ec: 1e260023     	fmov	w3, s1
 41a48f0: d280000f     	mov	x15, #0x0               // =0
 41a48f4: 1e260044     	fmov	w4, s2
 41a48f8: d280000e     	mov	x14, #0x0               // =0
 41a48fc: b3407c2f     	bfxil	x15, x1, #0, #32
 41a4900: 1e260061     	fmov	w1, s3
 41a4904: b3407c8e     	bfxil	x14, x4, #0, #32
 41a4908: b3607c6f     	bfi	x15, x3, #32, #32
 41a490c: 53007de2     	lsr	w2, w15, #0
 41a4910: 9e670041     	fmov	d1, x2
 41a4914: f94053e2     	ldr	x2, [sp, #0xa0]
 41a4918: b3607c2e     	bfi	x14, x1, #32, #32
 41a491c: eb16005f     	cmp	x2, x22
 41a4920: 5400092a     	b.ge	0x41a4a44 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0xf24>
 41a4924: f9406be2     	ldr	x2, [sp, #0xd0]
 41a4928: f100185f     	cmp	x2, #0x6
 41a492c: 540003e9     	b.ls	0x41a49a8 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0xe88>
 41a4930: f94043e0     	ldr	x0, [sp, #0x80]
 41a4934: 2518e140     	ptrue	p0.b, vl32
 41a4938: aa1503e1     	mov	x1, x21
 41a493c: d2800004     	mov	x4, #0x0                // =0
 41a4940: 8b0002a3     	add	x3, x21, x0
 41a4944: d503201f     	nop
 41a4948: bc746864     	ldr	s4, [x3, x20]
 41a494c: 91000484     	add	x4, x4, #0x1
 41a4950: bc7c6863     	ldr	s3, [x3, x28]
 41a4954: 8b1b0060     	add	x0, x3, x27
 41a4958: bd400062     	ldr	s2, [x3]
 41a495c: 8540c000     	ld1rw	{ z0.s }, p0/z, [x0]
 41a4960: bc7b6825     	ldr	s5, [x1, x27]
 41a4964: 05b43880     	insr	z0.s, s4
 41a4968: bc746824     	ldr	s4, [x1, x20]
 41a496c: 05b43860     	insr	z0.s, s3
 41a4970: bc7c6823     	ldr	s3, [x1, x28]
 41a4974: 05b43840     	insr	z0.s, s2
 41a4978: bd400022     	ldr	s2, [x1]
 41a497c: 05b438a0     	insr	z0.s, s5
 41a4980: 8b180063     	add	x3, x3, x24
 41a4984: 05b43880     	insr	z0.s, s4
 41a4988: 8b180021     	add	x1, x1, x24
 41a498c: 05b43860     	insr	z0.s, s3
 41a4990: 05b43840     	insr	z0.s, s2
 41a4994: 65982001     	fadda	s1, p0, s1, z0.s
 41a4998: eb19009f     	cmp	x4, x25
 41a499c: 54fffd61     	b.ne	0x41a4948 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0xe28>
 41a49a0: f94067e0     	ldr	x0, [sp, #0xc8]
 41a49a4: b4000500     	cbz	x0, 0x41a4a44 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0xf24>
 41a49a8: f9405fe0     	ldr	x0, [sp, #0xb8]
 41a49ac: bc606b40     	ldr	s0, [x26, x0]
 41a49b0: f94063e0     	ldr	x0, [sp, #0xc0]
 41a49b4: 1e202821     	fadd	s1, s1, s0
 41a49b8: eb16001f     	cmp	x0, x22
 41a49bc: 5400044a     	b.ge	0x41a4a44 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0xf24>
 41a49c0: f9406fe0     	ldr	x0, [sp, #0xd8]
 41a49c4: bc606b40     	ldr	s0, [x26, x0]
 41a49c8: f94073e0     	ldr	x0, [sp, #0xe0]
 41a49cc: 1e202821     	fadd	s1, s1, s0
 41a49d0: eb16001f     	cmp	x0, x22
 41a49d4: 5400038a     	b.ge	0x41a4a44 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0xf24>
 41a49d8: f94083e0     	ldr	x0, [sp, #0x100]
 41a49dc: bc606b40     	ldr	s0, [x26, x0]
 41a49e0: f9407fe0     	ldr	x0, [sp, #0xf8]
 41a49e4: 1e202821     	fadd	s1, s1, s0
 41a49e8: eb16001f     	cmp	x0, x22
 41a49ec: 540002ca     	b.ge	0x41a4a44 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0xf24>
 41a49f0: f94077e0     	ldr	x0, [sp, #0xe8]
 41a49f4: bc606b40     	ldr	s0, [x26, x0]
 41a49f8: f9407be0     	ldr	x0, [sp, #0xf0]
 41a49fc: 1e202821     	fadd	s1, s1, s0
 41a4a00: eb16001f     	cmp	x0, x22
 41a4a04: 5400020a     	b.ge	0x41a4a44 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0xf24>
 41a4a08: f94087e0     	ldr	x0, [sp, #0x108]
 41a4a0c: bc606b40     	ldr	s0, [x26, x0]
 41a4a10: f94097e0     	ldr	x0, [sp, #0x128]
 41a4a14: 1e202821     	fadd	s1, s1, s0
 41a4a18: eb16001f     	cmp	x0, x22
 41a4a1c: 5400014a     	b.ge	0x41a4a44 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0xf24>
 41a4a20: f9408be0     	ldr	x0, [sp, #0x110]
 41a4a24: bc606b40     	ldr	s0, [x26, x0]
 41a4a28: f94093e0     	ldr	x0, [sp, #0x120]
 41a4a2c: 1e202821     	fadd	s1, s1, s0
 41a4a30: eb16001f     	cmp	x0, x22
 41a4a34: 5400008a     	b.ge	0x41a4a44 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0xf24>
 41a4a38: f9408fe0     	ldr	x0, [sp, #0x118]
 41a4a3c: bc606b40     	ldr	s0, [x26, x0]
 41a4a40: 1e202821     	fadd	s1, s1, s0
 41a4a44: 9e6701e0     	fmov	d0, x15
 41a4a48: 93407dc0     	sxtw	x0, w14
 41a4a4c: 9e6701c2     	fmov	d2, x14
 41a4a50: 9e670004     	fmov	d4, x0
 41a4a54: 7f600400     	ushr	d0, d0, #0x20
 41a4a58: bd400263     	ldr	s3, [x19]
 41a4a5c: 7f600442     	ushr	d2, d2, #0x20
 41a4a60: 910006f7     	add	x23, x23, #0x1
 41a4a64: f94047e0     	ldr	x0, [sp, #0x88]
 41a4a68: 1e202820     	fadd	s0, s1, s0
 41a4a6c: 8b0002b5     	add	x21, x21, x0
 41a4a70: f9404be0     	ldr	x0, [sp, #0x90]
 41a4a74: 1e242800     	fadd	s0, s0, s4
 41a4a78: 1e222800     	fadd	s0, s0, s2
 41a4a7c: 1e202860     	fadd	s0, s3, s0
 41a4a80: bd000260     	str	s0, [x19]
 41a4a84: 8b000273     	add	x19, x19, x0
 41a4a88: f9405be0     	ldr	x0, [sp, #0xb0]
 41a4a8c: eb0002ff     	cmp	x23, x0
 41a4a90: 54fff1e1     	b.ne	0x41a48cc <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0xdac>
 41a4a94: a94153f3     	ldp	x19, x20, [sp, #0x10]
 41a4a98: a9425bf5     	ldp	x21, x22, [sp, #0x20]
 41a4a9c: a94363f7     	ldp	x23, x24, [sp, #0x30]
 41a4aa0: a9446bf9     	ldp	x25, x26, [sp, #0x40]
 41a4aa4: a94573fb     	ldp	x27, x28, [sp, #0x50]
 41a4aa8: a8d37bfd     	ldp	x29, x30, [sp], #0x130
 41a4aac: d65f03c0     	ret
 41a4ab0: f100029f     	cmp	x20, #0x0
 41a4ab4: a90573fb     	stp	x27, x28, [sp, #0x50]
 41a4ab8: 91000e9c     	add	x28, x20, #0x3
 41a4abc: 9a94b39c     	csel	x28, x28, x20, lt
 41a4ac0: eb1403fb     	negs	x27, x20
 41a4ac4: 92400680     	and	x0, x20, #0x3
 41a4ac8: 9240077b     	and	x27, x27, #0x3
 41a4acc: da9b441b     	csneg	x27, x0, x27, mi
 41a4ad0: 927ef788     	and	x8, x28, #0xfffffffffffffffc
 41a4ad4: d100076c     	sub	x12, x27, #0x1
 41a4ad8: 9342ff9c     	asr	x28, x28, #2
 41a4adc: 927df372     	and	x18, x27, #0xfffffffffffffff8
 41a4ae0: a9046bf9     	stp	x25, x26, [sp, #0x40]
 41a4ae4: f100199f     	cmp	x12, #0x6
 41a4ae8: a9406707     	ldp	x7, x25, [x24]
 41a4aec: 8b080252     	add	x18, x18, x8
 41a4af0: 9a929112     	csel	x18, x8, x18, ls
 41a4af4: 91001109     	add	x9, x8, #0x4
 41a4af8: 9b137f86     	mul	x6, x28, x19
 41a4afc: d343ff65     	lsr	x5, x27, #3
 41a4b00: d37ef660     	lsl	x0, x19, #2
 41a4b04: 92400b7b     	and	x27, x27, #0x7
 41a4b08: d280001a     	mov	x26, #0x0               // =0
 41a4b0c: d37ffa76     	lsl	x22, x19, #1
 41a4b10: 9b137e4f     	mul	x15, x18, x19
 41a4b14: f90043e0     	str	x0, [sp, #0x80]
 41a4b18: 9b134e4e     	madd	x14, x18, x19, x19
 41a4b1c: aa0503e0     	mov	x0, x5
 41a4b20: 9b137d29     	mul	x9, x9, x19
 41a4b24: aa1c03e3     	mov	x3, x28
 41a4b28: aa1503e5     	mov	x5, x21
 41a4b2c: aa1a03fc     	mov	x28, x26
 41a4b30: 9100064d     	add	x13, x18, #0x1
 41a4b34: aa0703fa     	mov	x26, x7
 41a4b38: 91000a4b     	add	x11, x18, #0x2
 41a4b3c: aa1b03e7     	mov	x7, x27
 41a4b40: d37df277     	lsl	x23, x19, #3
 41a4b44: 8b060b26     	add	x6, x25, x6, lsl #2
 41a4b48: 8b1302d8     	add	x24, x22, x19
 41a4b4c: aa1203fb     	mov	x27, x18
 41a4b50: aa0003f5     	mov	x21, x0
 41a4b54: f94043e1     	ldr	x1, [sp, #0x80]
 41a4b58: aa1903e0     	mov	x0, x25
 41a4b5c: aa1303e2     	mov	x2, x19
 41a4b60: a908abe3     	stp	x3, x10, [sp, #0x88]
 41a4b64: a909a3e5     	stp	x5, x8, [sp, #0x98]
 41a4b68: a90a9bee     	stp	x14, x6, [sp, #0xa8]
 41a4b6c: a90bafe9     	stp	x9, x11, [sp, #0xb8]
 41a4b70: a90cbfed     	stp	x13, x15, [sp, #0xc8]
 41a4b74: a90d93ec     	stp	x12, x4, [sp, #0xd8]
 41a4b78: f90077e7     	str	x7, [sp, #0xe8]
 41a4b7c: 97ff4e81     	bl	0x4178580 <_ZN2at6native12_GLOBAL__N_113multi_row_sumIfLl4ENS1_14CastLoadPolicyIffEEEESt5arrayIT_XT0_EEPKclll>
 41a4b80: 1e260000     	fmov	w0, s0
 41a4b84: 1e260021     	fmov	w1, s1
 41a4b88: a949a3e5     	ldp	x5, x8, [sp, #0x98]
 41a4b8c: 1e260042     	fmov	w2, s2
 41a4b90: d2800011     	mov	x17, #0x0               // =0
 41a4b94: d2800010     	mov	x16, #0x0               // =0
 41a4b98: b3407c11     	bfxil	x17, x0, #0, #32
 41a4b9c: 1e260060     	fmov	w0, s3
 41a4ba0: a948abe3     	ldp	x3, x10, [sp, #0x88]
 41a4ba4: b3407c50     	bfxil	x16, x2, #0, #32
 41a4ba8: b3607c31     	bfi	x17, x1, #32, #32
 41a4bac: a94a9bee     	ldp	x14, x6, [sp, #0xa8]
 41a4bb0: b3607c10     	bfi	x16, x0, #32, #32
 41a4bb4: a94bafe9     	ldp	x9, x11, [sp, #0xb8]
 41a4bb8: 53007e20     	lsr	w0, w17, #0
 41a4bbc: a94cbfed     	ldp	x13, x15, [sp, #0xc8]
 41a4bc0: 9e670001     	fmov	d1, x0
 41a4bc4: a94d93ec     	ldp	x12, x4, [sp, #0xd8]
 41a4bc8: f94077e7     	ldr	x7, [sp, #0xe8]
 41a4bcc: eb14011f     	cmp	x8, x20
 41a4bd0: 5400082a     	b.ge	0x41a4cd4 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x11b4>
 41a4bd4: f100199f     	cmp	x12, #0x6
 41a4bd8: 54000389     	b.ls	0x41a4c48 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x1128>
 41a4bdc: 8b090320     	add	x0, x25, x9
 41a4be0: aa0603e1     	mov	x1, x6
 41a4be4: d2800002     	mov	x2, #0x0                // =0
 41a4be8: 2518e140     	ptrue	p0.b, vl32
 41a4bec: bc766804     	ldr	s4, [x0, x22]
 41a4bf0: 91000442     	add	x2, x2, #0x1
 41a4bf4: bc736803     	ldr	s3, [x0, x19]
 41a4bf8: 8b180012     	add	x18, x0, x24
 41a4bfc: bd400002     	ldr	s2, [x0]
 41a4c00: 8540c240     	ld1rw	{ z0.s }, p0/z, [x18]
 41a4c04: bc786825     	ldr	s5, [x1, x24]
 41a4c08: 05b43880     	insr	z0.s, s4
 41a4c0c: bc766824     	ldr	s4, [x1, x22]
 41a4c10: 05b43860     	insr	z0.s, s3
 41a4c14: bc736823     	ldr	s3, [x1, x19]
 41a4c18: 05b43840     	insr	z0.s, s2
 41a4c1c: bd400022     	ldr	s2, [x1]
 41a4c20: 05b438a0     	insr	z0.s, s5
 41a4c24: 8b170000     	add	x0, x0, x23
 41a4c28: 05b43880     	insr	z0.s, s4
 41a4c2c: 8b170021     	add	x1, x1, x23
 41a4c30: 05b43860     	insr	z0.s, s3
 41a4c34: 05b43840     	insr	z0.s, s2
 41a4c38: 65982001     	fadda	s1, p0, s1, z0.s
 41a4c3c: eb15005f     	cmp	x2, x21
 41a4c40: 54fffd61     	b.ne	0x41a4bec <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x10cc>
 41a4c44: b4000487     	cbz	x7, 0x41a4cd4 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x11b4>
 41a4c48: bc6f6b20     	ldr	s0, [x25, x15]
 41a4c4c: 1e202821     	fadd	s1, s1, s0
 41a4c50: eb1401bf     	cmp	x13, x20
 41a4c54: 5400040a     	b.ge	0x41a4cd4 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x11b4>
 41a4c58: bc6e6b20     	ldr	s0, [x25, x14]
 41a4c5c: 1e202821     	fadd	s1, s1, s0
 41a4c60: eb14017f     	cmp	x11, x20
 41a4c64: 5400038a     	b.ge	0x41a4cd4 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x11b4>
 41a4c68: 9b0b7e61     	mul	x1, x19, x11
 41a4c6c: 91000f60     	add	x0, x27, #0x3
 41a4c70: bc616b20     	ldr	s0, [x25, x1]
 41a4c74: 1e202821     	fadd	s1, s1, s0
 41a4c78: eb14001f     	cmp	x0, x20
 41a4c7c: 540002ca     	b.ge	0x41a4cd4 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x11b4>
 41a4c80: 9b007e60     	mul	x0, x19, x0
 41a4c84: 91001361     	add	x1, x27, #0x4
 41a4c88: bc606b20     	ldr	s0, [x25, x0]
 41a4c8c: 1e202821     	fadd	s1, s1, s0
 41a4c90: eb14003f     	cmp	x1, x20
 41a4c94: 5400020a     	b.ge	0x41a4cd4 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x11b4>
 41a4c98: 8b000260     	add	x0, x19, x0
 41a4c9c: 91001761     	add	x1, x27, #0x5
 41a4ca0: bc606b20     	ldr	s0, [x25, x0]
 41a4ca4: 1e202821     	fadd	s1, s1, s0
 41a4ca8: eb14003f     	cmp	x1, x20
 41a4cac: 5400014a     	b.ge	0x41a4cd4 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x11b4>
 41a4cb0: 8b000260     	add	x0, x19, x0
 41a4cb4: 91001b61     	add	x1, x27, #0x6
 41a4cb8: bc606b20     	ldr	s0, [x25, x0]
 41a4cbc: 1e202821     	fadd	s1, s1, s0
 41a4cc0: eb14003f     	cmp	x1, x20
 41a4cc4: 5400008a     	b.ge	0x41a4cd4 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x11b4>
 41a4cc8: 8b130321     	add	x1, x25, x19
 41a4ccc: bc606820     	ldr	s0, [x1, x0]
 41a4cd0: 1e202821     	fadd	s1, s1, s0
 41a4cd4: 9e670220     	fmov	d0, x17
 41a4cd8: 93407e00     	sxtw	x0, w16
 41a4cdc: 9e670202     	fmov	d2, x16
 41a4ce0: 9e670004     	fmov	d4, x0
 41a4ce4: 7f600400     	ushr	d0, d0, #0x20
 41a4ce8: bd400343     	ldr	s3, [x26]
 41a4cec: 7f600442     	ushr	d2, d2, #0x20
 41a4cf0: 9100079c     	add	x28, x28, #0x1
 41a4cf4: 8b0a0339     	add	x25, x25, x10
 41a4cf8: 8b0a00c6     	add	x6, x6, x10
 41a4cfc: 1e202820     	fadd	s0, s1, s0
 41a4d00: 1e242800     	fadd	s0, s0, s4
 41a4d04: 1e222800     	fadd	s0, s0, s2
 41a4d08: 1e202860     	fadd	s0, s3, s0
 41a4d0c: bd000340     	str	s0, [x26]
 41a4d10: 8b05035a     	add	x26, x26, x5
 41a4d14: eb04039f     	cmp	x28, x4
 41a4d18: 54ffebe0     	b.eq	0x41a4a94 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0xf74>
 41a4d1c: 17ffff8e     	b	0x41a4b54 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x1034>
 41a4d20: f100009f     	cmp	x4, #0x0
 41a4d24: 54ff732d     	b.le	0x41a3b88 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x68>
 41a4d28: a940230d     	ldp	x13, x8, [x24]
 41a4d2c: 2518e140     	ptrue	p0.b, vl32
 41a4d30: 9345fe86     	asr	x6, x20, #5
 41a4d34: 2518e403     	pfalse	p3.b
 41a4d38: 9343fe8b     	asr	x11, x20, #3
 41a4d3c: d280000e     	mov	x14, #0x0               // =0
 41a4d40: d37ef4d1     	lsl	x17, x6, #2
 41a4d44: d379e0c5     	lsl	x5, x6, #7
 41a4d48: eb11017f     	cmp	x11, x17
 41a4d4c: cb0503f0     	neg	x16, x5
 41a4d50: 9a91a16c     	csel	x12, x11, x17, ge
 41a4d54: 6d0627e8     	stp	d8, d9, [sp, #0x60]
 41a4d58: cb080210     	sub	x16, x16, x8
 41a4d5c: d37df192     	lsl	x18, x12, #3
 41a4d60: 8b050105     	add	x5, x8, x5
 41a4d64: d37be98c     	lsl	x12, x12, #5
 41a4d68: aa0803e7     	mov	x7, x8
 41a4d6c: 8b0b1509     	add	x9, x8, x11, lsl #5
 41a4d70: cb12028f     	sub	x15, x20, x18
 41a4d74: 25af1fe2     	whilelo	p2.s, xzr, x15
 41a4d78: fd003bea     	str	d10, [sp, #0x70]
 41a4d7c: f1017e9f     	cmp	x20, #0x5f
 41a4d80: 5400216d     	b.le	0x41a51ac <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x168c>
 41a4d84: d10004c1     	sub	x1, x6, #0x1
 41a4d88: 52800800     	mov	w0, #0x40               // =64
 41a4d8c: dac01021     	clz	x1, x1
 41a4d90: 4b010000     	sub	w0, w0, w1
 41a4d94: 71004c1f     	cmp	w0, #0x13
 41a4d98: 5400200d     	b.le	0x41a5198 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x1678>
 41a4d9c: 93427c00     	sbfx	x0, x0, #2, #30
 41a4da0: 52800023     	mov	w3, #0x1                // =1
 41a4da4: 2a0003e1     	mov	w1, w0
 41a4da8: 1ac02063     	lsl	w3, w3, w0
 41a4dac: 93407c63     	sxtw	x3, w3
 41a4db0: d1000462     	sub	x2, x3, #0x1
 41a4db4: eb0300df     	cmp	x6, x3
 41a4db8: 5400216b     	b.lt	0x41a51e4 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x16c4>
 41a4dbc: d37ff800     	lsl	x0, x0, #1
 41a4dc0: d379e077     	lsl	x23, x3, #7
 41a4dc4: 9ac12056     	lsl	x22, x2, x1
 41a4dc8: 8b0702e1     	add	x1, x23, x7
 41a4dcc: 9ac02053     	lsl	x19, x2, x0
 41a4dd0: aa0303e2     	mov	x2, x3
 41a4dd4: d2800000     	mov	x0, #0x0                // =0
 41a4dd8: 25b8c010     	mov	z16.s, #0x0             // =0
 41a4ddc: 04703216     	mov	z22.d, z16.d
 41a4de0: 04703218     	mov	z24.d, z16.d
 41a4de4: 04703217     	mov	z23.d, z16.d
 41a4de8: 04703211     	mov	z17.d, z16.d
 41a4dec: 04703214     	mov	z20.d, z16.d
 41a4df0: 04703215     	mov	z21.d, z16.d
 41a4df4: 04703213     	mov	z19.d, z16.d
 41a4df8: 04703208     	mov	z8.d, z16.d
 41a4dfc: 04703209     	mov	z9.d, z16.d
 41a4e00: 0470320a     	mov	z10.d, z16.d
 41a4e04: 04703212     	mov	z18.d, z16.d
 41a4e08: 8b001ce0     	add	x0, x7, x0, lsl #7
 41a4e0c: 25b8c000     	mov	z0.s, #0x0              // =0
 41a4e10: 04603003     	mov	z3.d, z0.d
 41a4e14: 04603002     	mov	z2.d, z0.d
 41a4e18: 04603001     	mov	z1.d, z0.d
 41a4e1c: d503201f     	nop
 41a4e20: a540a007     	ld1w	{ z7.s }, p0/z, [x0]
 41a4e24: a541a006     	ld1w	{ z6.s }, p0/z, [x0, #0x1, mul vl]
 41a4e28: a542a005     	ld1w	{ z5.s }, p0/z, [x0, #0x2, mul vl]
 41a4e2c: a543a004     	ld1w	{ z4.s }, p0/z, [x0, #0x3, mul vl]
 41a4e30: 91020000     	add	x0, x0, #0x80
 41a4e34: 65870021     	fadd	z1.s, z1.s, z7.s
 41a4e38: 65860042     	fadd	z2.s, z2.s, z6.s
 41a4e3c: 65850063     	fadd	z3.s, z3.s, z5.s
 41a4e40: 65840000     	fadd	z0.s, z0.s, z4.s
 41a4e44: eb00003f     	cmp	x1, x0
 41a4e48: 54fffec1     	b.ne	0x41a4e20 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x1300>
 41a4e4c: aa0203e0     	mov	x0, x2
 41a4e50: 65810252     	fadd	z18.s, z18.s, z1.s
 41a4e54: 6582014a     	fadd	z10.s, z10.s, z2.s
 41a4e58: 65830129     	fadd	z9.s, z9.s, z3.s
 41a4e5c: 65800108     	fadd	z8.s, z8.s, z0.s
 41a4e60: ea16005f     	tst	x2, x22
 41a4e64: 54000261     	b.ne	0x41a4eb0 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x1390>
 41a4e68: 65920273     	fadd	z19.s, z19.s, z18.s
 41a4e6c: 658a02b5     	fadd	z21.s, z21.s, z10.s
 41a4e70: 65890294     	fadd	z20.s, z20.s, z9.s
 41a4e74: 65880231     	fadd	z17.s, z17.s, z8.s
 41a4e78: ea13005f     	tst	x2, x19
 41a4e7c: 540012e1     	b.ne	0x41a50d8 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x15b8>
 41a4e80: 65910210     	fadd	z16.s, z16.s, z17.s
 41a4e84: 659302f7     	fadd	z23.s, z23.s, z19.s
 41a4e88: 25b8c011     	mov	z17.s, #0x0             // =0
 41a4e8c: 65950318     	fadd	z24.s, z24.s, z21.s
 41a4e90: 659402d6     	fadd	z22.s, z22.s, z20.s
 41a4e94: 04713235     	mov	z21.d, z17.d
 41a4e98: 04713234     	mov	z20.d, z17.d
 41a4e9c: 04713233     	mov	z19.d, z17.d
 41a4ea0: 04713228     	mov	z8.d, z17.d
 41a4ea4: 04713229     	mov	z9.d, z17.d
 41a4ea8: 0471322a     	mov	z10.d, z17.d
 41a4eac: 04713232     	mov	z18.d, z17.d
 41a4eb0: 8b020062     	add	x2, x3, x2
 41a4eb4: 8b170021     	add	x1, x1, x23
 41a4eb8: eb0200df     	cmp	x6, x2
 41a4ebc: 54fffa6a     	b.ge	0x41a4e08 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x12e8>
 41a4ec0: eb0000df     	cmp	x6, x0
 41a4ec4: 54001b0d     	b.le	0x41a5224 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x1704>
 41a4ec8: 8b001ce0     	add	x0, x7, x0, lsl #7
 41a4ecc: 25b8c001     	mov	z1.s, #0x0              // =0
 41a4ed0: 04613023     	mov	z3.d, z1.d
 41a4ed4: 04613022     	mov	z2.d, z1.d
 41a4ed8: 04613020     	mov	z0.d, z1.d
 41a4edc: a540a007     	ld1w	{ z7.s }, p0/z, [x0]
 41a4ee0: a541a006     	ld1w	{ z6.s }, p0/z, [x0, #0x1, mul vl]
 41a4ee4: a542a005     	ld1w	{ z5.s }, p0/z, [x0, #0x2, mul vl]
 41a4ee8: a543a004     	ld1w	{ z4.s }, p0/z, [x0, #0x3, mul vl]
 41a4eec: 91020000     	add	x0, x0, #0x80
 41a4ef0: 65870000     	fadd	z0.s, z0.s, z7.s
 41a4ef4: 65860042     	fadd	z2.s, z2.s, z6.s
 41a4ef8: 65850063     	fadd	z3.s, z3.s, z5.s
 41a4efc: 65840021     	fadd	z1.s, z1.s, z4.s
 41a4f00: eb0000bf     	cmp	x5, x0
 41a4f04: 54fffec1     	b.ne	0x41a4edc <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x13bc>
 41a4f08: 65920000     	fadd	z0.s, z0.s, z18.s
 41a4f0c: 658a0042     	fadd	z2.s, z2.s, z10.s
 41a4f10: 65930000     	fadd	z0.s, z0.s, z19.s
 41a4f14: 65950042     	fadd	z2.s, z2.s, z21.s
 41a4f18: 65890063     	fadd	z3.s, z3.s, z9.s
 41a4f1c: 65880021     	fadd	z1.s, z1.s, z8.s
 41a4f20: 65940063     	fadd	z3.s, z3.s, z20.s
 41a4f24: 65910021     	fadd	z1.s, z1.s, z17.s
 41a4f28: aa0503e0     	mov	x0, x5
 41a4f2c: 65970000     	fadd	z0.s, z0.s, z23.s
 41a4f30: 65980042     	fadd	z2.s, z2.s, z24.s
 41a4f34: 65960063     	fadd	z3.s, z3.s, z22.s
 41a4f38: 65900021     	fadd	z1.s, z1.s, z16.s
 41a4f3c: eb11017f     	cmp	x11, x17
 41a4f40: 540000cd     	b.le	0x41a4f58 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x1438>
 41a4f44: a540a004     	ld1w	{ z4.s }, p0/z, [x0]
 41a4f48: 91008000     	add	x0, x0, #0x20
 41a4f4c: 65840000     	fadd	z0.s, z0.s, z4.s
 41a4f50: eb09001f     	cmp	x0, x9
 41a4f54: 54ffff81     	b.ne	0x41a4f44 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x1424>
 41a4f58: 65820000     	fadd	z0.s, z0.s, z2.s
 41a4f5c: 65830000     	fadd	z0.s, z0.s, z3.s
 41a4f60: 65810000     	fadd	z0.s, z0.s, z1.s
 41a4f64: eb14025f     	cmp	x18, x20
 41a4f68: 540015aa     	b.ge	0x41a521c <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x16fc>
 41a4f6c: 8b1000a0     	add	x0, x5, x16
 41a4f70: 0f000401     	movi	v1.2s, #0x0
 41a4f74: 8b0c0000     	add	x0, x0, x12
 41a4f78: d2800001     	mov	x1, #0x0                // =0
 41a4f7c: 8b000100     	add	x0, x8, x0
 41a4f80: 25824841     	mov	p1.b, p2.b
 41a4f84: a5414402     	ld1w	{ z2.s }, p1/z, [x0, x1, lsl #2]
 41a4f88: 91002021     	add	x1, x1, #0x8
 41a4f8c: 65982441     	fadda	s1, p1, s1, z2.s
 41a4f90: 25af1c21     	whilelo	p1.s, x1, x15
 41a4f94: 54ffff81     	b.ne	0x41a4f84 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x1464>
 41a4f98: 5e0c0408     	mov	s8, v0.s[1]
 41a4f9c: 05642005     	mov	z5.s, z0.s[4]
 41a4fa0: 1e202821     	fadd	s1, s1, s0
 41a4fa4: 056c2004     	mov	z4.s, z0.s[5]
 41a4fa8: 5e140407     	mov	s7, v0.s[2]
 41a4fac: 05742003     	mov	z3.s, z0.s[6]
 41a4fb0: 5e1c0406     	mov	s6, v0.s[3]
 41a4fb4: 05a38c00     	lastb	s0, p3, z0.s
 41a4fb8: bd4001a2     	ldr	s2, [x13]
 41a4fbc: 910005ce     	add	x14, x14, #0x1
 41a4fc0: 1e212901     	fadd	s1, s8, s1
 41a4fc4: 8b0a00e7     	add	x7, x7, x10
 41a4fc8: 8b0a00a5     	add	x5, x5, x10
 41a4fcc: 8b0a0129     	add	x9, x9, x10
 41a4fd0: 1e2128e1     	fadd	s1, s7, s1
 41a4fd4: 1e2128c1     	fadd	s1, s6, s1
 41a4fd8: 1e2128a1     	fadd	s1, s5, s1
 41a4fdc: 1e212881     	fadd	s1, s4, s1
 41a4fe0: 1e212861     	fadd	s1, s3, s1
 41a4fe4: 1e212800     	fadd	s0, s0, s1
 41a4fe8: 1e202840     	fadd	s0, s2, s0
 41a4fec: bd0001a0     	str	s0, [x13]
 41a4ff0: 8b1501ad     	add	x13, x13, x21
 41a4ff4: eb0e009f     	cmp	x4, x14
 41a4ff8: 54ffec21     	b.ne	0x41a4d7c <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x125c>
 41a4ffc: 6d4627e8     	ldp	d8, d9, [sp, #0x60]
 41a5000: fd403bea     	ldr	d10, [sp, #0x70]
 41a5004: 17fffae1     	b	0x41a3b88 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x68>
 41a5008: 25b8c006     	mov	z6.s, #0x0              // =0
 41a500c: 046630d1     	mov	z17.d, z6.d
 41a5010: 046630d2     	mov	z18.d, z6.d
 41a5014: 046630c7     	mov	z7.d, z6.d
 41a5018: 17fffb59     	b	0x41a3d7c <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x25c>
 41a501c: 25b8c015     	mov	z21.s, #0x0             // =0
 41a5020: d2800001     	mov	x1, #0x0                // =0
 41a5024: 047532b7     	mov	z23.d, z21.d
 41a5028: 047532b8     	mov	z24.d, z21.d
 41a502c: 047532b6     	mov	z22.d, z21.d
 41a5030: 047532a5     	mov	z5.d, z21.d
 41a5034: 047532b3     	mov	z19.d, z21.d
 41a5038: 047532b4     	mov	z20.d, z21.d
 41a503c: 047532b0     	mov	z16.d, z21.d
 41a5040: 047532a6     	mov	z6.d, z21.d
 41a5044: 047532b1     	mov	z17.d, z21.d
 41a5048: 047532b2     	mov	z18.d, z21.d
 41a504c: 047532a7     	mov	z7.d, z21.d
 41a5050: 17fffb4f     	b	0x41a3d8c <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x26c>
 41a5054: f1001c9f     	cmp	x4, #0x7
 41a5058: 54ff590d     	b.le	0x41a3b78 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x58>
 41a505c: a9046bf9     	stp	x25, x26, [sp, #0x40]
 41a5060: a90573fb     	stp	x27, x28, [sp, #0x50]
 41a5064: 17fffad6     	b	0x41a3bbc <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x9c>
 41a5068: 25b8c000     	mov	z0.s, #0x0              // =0
 41a506c: 04603002     	mov	z2.d, z0.d
 41a5070: 04603003     	mov	z3.d, z0.d
 41a5074: 04603001     	mov	z1.d, z0.d
 41a5078: 17fffb58     	b	0x41a3dd8 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x2b8>
 41a507c: fd403bea     	ldr	d10, [sp, #0x70]
 41a5080: 17fffcc1     	b	0x41a4384 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x864>
 41a5084: 25b8c006     	mov	z6.s, #0x0              // =0
 41a5088: 046630d0     	mov	z16.d, z6.d
 41a508c: 046630d2     	mov	z18.d, z6.d
 41a5090: 046630d1     	mov	z17.d, z6.d
 41a5094: 17fffc59     	b	0x41a41f8 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x6d8>
 41a5098: 25b8c007     	mov	z7.s, #0x0              // =0
 41a509c: d280000b     	mov	x11, #0x0               // =0
 41a50a0: 046730f6     	mov	z22.d, z7.d
 41a50a4: 046730f8     	mov	z24.d, z7.d
 41a50a8: 046730f7     	mov	z23.d, z7.d
 41a50ac: 046730e5     	mov	z5.d, z7.d
 41a50b0: 046730f4     	mov	z20.d, z7.d
 41a50b4: 046730f3     	mov	z19.d, z7.d
 41a50b8: 046730f5     	mov	z21.d, z7.d
 41a50bc: 046730e6     	mov	z6.d, z7.d
 41a50c0: 046730f0     	mov	z16.d, z7.d
 41a50c4: 046730f2     	mov	z18.d, z7.d
 41a50c8: 046730f1     	mov	z17.d, z7.d
 41a50cc: 17fffc50     	b	0x41a420c <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x6ec>
 41a50d0: d2800019     	mov	x25, #0x0               // =0
 41a50d4: 17fffdbc     	b	0x41a47c4 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0xca4>
 41a50d8: 25b8c008     	mov	z8.s, #0x0              // =0
 41a50dc: 04683109     	mov	z9.d, z8.d
 41a50e0: 0468310a     	mov	z10.d, z8.d
 41a50e4: 04683112     	mov	z18.d, z8.d
 41a50e8: 17ffff72     	b	0x41a4eb0 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x1390>
 41a50ec: 25b8c001     	mov	z1.s, #0x0              // =0
 41a50f0: 04613022     	mov	z2.d, z1.d
 41a50f4: 04613023     	mov	z3.d, z1.d
 41a50f8: 04613020     	mov	z0.d, z1.d
 41a50fc: 17fffc5a     	b	0x41a4264 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x744>
 41a5100: d37ffabc     	lsl	x28, x21, #1
 41a5104: d37ef6b7     	lsl	x23, x21, #2
 41a5108: 8b15038d     	add	x13, x28, x21
 41a510c: d37df2b9     	lsl	x25, x21, #3
 41a5110: a940070f     	ldp	x15, x1, [x24]
 41a5114: d37ff9a0     	lsl	x0, x13, #1
 41a5118: 8b1502ee     	add	x14, x23, x21
 41a511c: cb150330     	sub	x16, x25, x21
 41a5120: d2800002     	mov	x2, #0x0                // =0
 41a5124: 17fffbcc     	b	0x41a4054 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x534>
 41a5128: 25b8c016     	mov	z22.s, #0x0             // =0
 41a512c: d2800001     	mov	x1, #0x0                // =0
 41a5130: 047632d4     	mov	z20.d, z22.d
 41a5134: 047632d0     	mov	z16.d, z22.d
 41a5138: 047632c7     	mov	z7.d, z22.d
 41a513c: 047632c5     	mov	z5.d, z22.d
 41a5140: 047632c6     	mov	z6.d, z22.d
 41a5144: 047632d3     	mov	z19.d, z22.d
 41a5148: 047632d1     	mov	z17.d, z22.d
 41a514c: 047632d2     	mov	z18.d, z22.d
 41a5150: 047632d5     	mov	z21.d, z22.d
 41a5154: 047632d7     	mov	z23.d, z22.d
 41a5158: 047632d8     	mov	z24.d, z22.d
 41a515c: 17fffb0e     	b	0x41a3d94 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x274>
 41a5160: 25b8c007     	mov	z7.s, #0x0              // =0
 41a5164: d280000b     	mov	x11, #0x0               // =0
 41a5168: 046730f6     	mov	z22.d, z7.d
 41a516c: 046730f2     	mov	z18.d, z7.d
 41a5170: 046730f1     	mov	z17.d, z7.d
 41a5174: 046730f8     	mov	z24.d, z7.d
 41a5178: 046730f7     	mov	z23.d, z7.d
 41a517c: 046730f0     	mov	z16.d, z7.d
 41a5180: 046730f5     	mov	z21.d, z7.d
 41a5184: 046730e5     	mov	z5.d, z7.d
 41a5188: 046730f4     	mov	z20.d, z7.d
 41a518c: 046730f3     	mov	z19.d, z7.d
 41a5190: 046730e6     	mov	z6.d, z7.d
 41a5194: 17fffc20     	b	0x41a4214 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x6f4>
 41a5198: d2800080     	mov	x0, #0x4                // =4
 41a519c: d28001e2     	mov	x2, #0xf                // =15
 41a51a0: 2a0003e1     	mov	w1, w0
 41a51a4: d2800203     	mov	x3, #0x10               // =16
 41a51a8: 17ffff03     	b	0x41a4db4 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x1294>
 41a51ac: 25b8c010     	mov	z16.s, #0x0             // =0
 41a51b0: d2800000     	mov	x0, #0x0                // =0
 41a51b4: 04703216     	mov	z22.d, z16.d
 41a51b8: 04703218     	mov	z24.d, z16.d
 41a51bc: 04703217     	mov	z23.d, z16.d
 41a51c0: 04703211     	mov	z17.d, z16.d
 41a51c4: 04703214     	mov	z20.d, z16.d
 41a51c8: 04703215     	mov	z21.d, z16.d
 41a51cc: 04703213     	mov	z19.d, z16.d
 41a51d0: 04703208     	mov	z8.d, z16.d
 41a51d4: 04703209     	mov	z9.d, z16.d
 41a51d8: 0470320a     	mov	z10.d, z16.d
 41a51dc: 04703212     	mov	z18.d, z16.d
 41a51e0: 17ffff38     	b	0x41a4ec0 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x13a0>
 41a51e4: 25b8c010     	mov	z16.s, #0x0             // =0
 41a51e8: d2800000     	mov	x0, #0x0                // =0
 41a51ec: 04703212     	mov	z18.d, z16.d
 41a51f0: 04703215     	mov	z21.d, z16.d
 41a51f4: 04703218     	mov	z24.d, z16.d
 41a51f8: 0470320a     	mov	z10.d, z16.d
 41a51fc: 04703208     	mov	z8.d, z16.d
 41a5200: 04703209     	mov	z9.d, z16.d
 41a5204: 04703214     	mov	z20.d, z16.d
 41a5208: 04703211     	mov	z17.d, z16.d
 41a520c: 04703213     	mov	z19.d, z16.d
 41a5210: 04703216     	mov	z22.d, z16.d
 41a5214: 04703217     	mov	z23.d, z16.d
 41a5218: 17ffff2c     	b	0x41a4ec8 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x13a8>
 41a521c: 0f000401     	movi	v1.2s, #0x0
 41a5220: 17ffff5e     	b	0x41a4f98 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x1478>
 41a5224: 25b8c001     	mov	z1.s, #0x0              // =0
 41a5228: 04613023     	mov	z3.d, z1.d
 41a522c: 04613022     	mov	z2.d, z1.d
 41a5230: 04613020     	mov	z0.d, z1.d
 41a5234: 17ffff35     	b	0x41a4f08 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x13e8>
