00000000033f70c0 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll>:
 33f70c0: a9b97bfd     	stp	x29, x30, [sp, #-0x70]!
 33f70c4: aa0303ee     	mov	x14, x3
 33f70c8: 910003fd     	mov	x29, sp
 33f70cc: a9403c40     	ldp	x0, x15, [x2]
 33f70d0: a90153f3     	stp	x19, x20, [sp, #0x10]
 33f70d4: a9025bf5     	stp	x21, x22, [sp, #0x20]
 33f70d8: aa0403f6     	mov	x22, x4
 33f70dc: a90363f7     	stp	x23, x24, [sp, #0x30]
 33f70e0: aa0103f8     	mov	x24, x1
 33f70e4: a9415454     	ldp	x20, x21, [x2, #0x10]
 33f70e8: b4000100     	cbz	x0, 0x33f7108 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x48>
 33f70ec: b5000394     	cbnz	x20, 0x33f715c <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x9c>
 33f70f0: aa0f03e2     	mov	x2, x15
 33f70f4: aa0303f6     	mov	x22, x3
 33f70f8: aa1503ef     	mov	x15, x21
 33f70fc: aa0403ee     	mov	x14, x4
 33f7100: aa0203f5     	mov	x21, x2
 33f7104: aa0003f4     	mov	x20, x0
 33f7108: f10011ff     	cmp	x15, #0x4
 33f710c: 54000180     	b.eq	0x33f713c <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x7c>
 33f7110: f10012bf     	cmp	x21, #0x4
 33f7114: 54001f60     	b.eq	0x33f7500 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x440>
 33f7118: eb0f02bf     	cmp	x21, x15
 33f711c: 540005ad     	b.le	0x33f71d0 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x110>
 33f7120: f10002df     	cmp	x22, #0x0
 33f7124: 5400152c     	b.gt	0x33f73c8 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x308>
 33f7128: a94153f3     	ldp	x19, x20, [sp, #0x10]
 33f712c: a9425bf5     	ldp	x21, x22, [sp, #0x20]
 33f7130: a94363f7     	ldp	x23, x24, [sp, #0x30]
 33f7134: a8c77bfd     	ldp	x29, x30, [sp], #0x70
 33f7138: d65f03c0     	ret
 33f713c: f1000ddf     	cmp	x14, #0x3
 33f7140: 54001b8c     	b.gt	0x33f74b0 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x3f0>
 33f7144: f10012bf     	cmp	x21, #0x4
 33f7148: 54fffe81     	b.ne	0x33f7118 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x58>
 33f714c: f1000edf     	cmp	x22, #0x3
 33f7150: 54001c4c     	b.gt	0x33f74d8 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x418>
 33f7154: d2800017     	mov	x23, #0x0               // =0
 33f7158: 1400005a     	b	0x33f72c0 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x200>
 33f715c: f100009f     	cmp	x4, #0x0
 33f7160: 54fffe4d     	b.le	0x33f7128 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x68>
 33f7164: a9402025     	ldp	x5, x8, [x1]
 33f7168: d2800004     	mov	x4, #0x0                // =0
 33f716c: aa0503e7     	mov	x7, x5
 33f7170: aa0803e6     	mov	x6, x8
 33f7174: aa0603e3     	mov	x3, x6
 33f7178: aa0703e1     	mov	x1, x7
 33f717c: d2800002     	mov	x2, #0x0                // =0
 33f7180: f10001df     	cmp	x14, #0x0
 33f7184: 5400014d     	b.le	0x33f71ac <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0xec>
 33f7188: bd400020     	ldr	s0, [x1]
 33f718c: 91000442     	add	x2, x2, #0x1
 33f7190: bd400061     	ldr	s1, [x3]
 33f7194: 8b0f0063     	add	x3, x3, x15
 33f7198: 1e212800     	fadd	s0, s0, s1
 33f719c: bd000020     	str	s0, [x1]
 33f71a0: 8b000021     	add	x1, x1, x0
 33f71a4: eb0201df     	cmp	x14, x2
 33f71a8: 54ffff01     	b.ne	0x33f7188 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0xc8>
 33f71ac: 91000484     	add	x4, x4, #0x1
 33f71b0: 8b1400e7     	add	x7, x7, x20
 33f71b4: 8b1500c6     	add	x6, x6, x21
 33f71b8: eb16009f     	cmp	x4, x22
 33f71bc: 54fffdc1     	b.ne	0x33f7174 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0xb4>
 33f71c0: 9b041685     	madd	x5, x20, x4, x5
 33f71c4: 9b0422a4     	madd	x4, x21, x4, x8
 33f71c8: a9001305     	stp	x5, x4, [x24]
 33f71cc: 17ffffd7     	b	0x33f7128 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x68>
 33f71d0: f1000edf     	cmp	x22, #0x3
 33f71d4: 54fffc0d     	b.le	0x33f7154 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x94>
 33f71d8: a90573fb     	stp	x27, x28, [sp, #0x50]
 33f71dc: d10012c0     	sub	x0, x22, #0x4
 33f71e0: d37ef697     	lsl	x23, x20, #2
 33f71e4: a9407312     	ldp	x18, x28, [x24]
 33f71e8: a9046bf9     	stp	x25, x26, [sp, #0x40]
 33f71ec: 927ef419     	and	x25, x0, #0xfffffffffffffffc
 33f71f0: 91001339     	add	x25, x25, #0x4
 33f71f4: d37ef6ba     	lsl	x26, x21, #2
 33f71f8: d280001b     	mov	x27, #0x0               // =0
 33f71fc: f90037e0     	str	x0, [sp, #0x68]
 33f7200: 8b140653     	add	x19, x18, x20, lsl #1
 33f7204: d503201f     	nop
 33f7208: aa0f03e1     	mov	x1, x15
 33f720c: aa1c03e0     	mov	x0, x28
 33f7210: aa0e03e3     	mov	x3, x14
 33f7214: aa1503e2     	mov	x2, x21
 33f7218: 97ff76fe     	bl	0x33d4e10 <_ZN2at6native12_GLOBAL__N_113multi_row_sumIfLl4ENS1_14CastLoadPolicyIffEEEESt5arrayIT_XT0_EEPKclll>
 33f721c: 1e260001     	fmov	w1, s0
 33f7220: 1e260024     	fmov	w4, s1
 33f7224: d2800003     	mov	x3, #0x0                // =0
 33f7228: bd400244     	ldr	s4, [x18]
 33f722c: 1e260045     	fmov	w5, s2
 33f7230: d2800002     	mov	x2, #0x0                // =0
 33f7234: 9100137b     	add	x27, x27, #0x4
 33f7238: b3407c23     	bfxil	x3, x1, #0, #32
 33f723c: 1e260061     	fmov	w1, s3
 33f7240: 8b1a039c     	add	x28, x28, x26
 33f7244: b3607c83     	bfi	x3, x4, #32, #32
 33f7248: 9e670060     	fmov	d0, x3
 33f724c: b3407ca2     	bfxil	x2, x5, #0, #32
 33f7250: 93407c60     	sxtw	x0, w3
 33f7254: 9e670002     	fmov	d2, x0
 33f7258: 7f600401     	ushr	d1, d0, #0x20
 33f725c: b3607c22     	bfi	x2, x1, #32, #32
 33f7260: 1e222884     	fadd	s4, s4, s2
 33f7264: 9e670040     	fmov	d0, x2
 33f7268: 93407c40     	sxtw	x0, w2
 33f726c: 9e670003     	fmov	d3, x0
 33f7270: 7f600400     	ushr	d0, d0, #0x20
 33f7274: bd000244     	str	s4, [x18]
 33f7278: bc746a42     	ldr	s2, [x18, x20]
 33f727c: 1e212841     	fadd	s1, s2, s1
 33f7280: bc346a41     	str	s1, [x18, x20]
 33f7284: 8b170252     	add	x18, x18, x23
 33f7288: bd400261     	ldr	s1, [x19]
 33f728c: 1e232821     	fadd	s1, s1, s3
 33f7290: bd000261     	str	s1, [x19]
 33f7294: bc746a61     	ldr	s1, [x19, x20]
 33f7298: 1e202820     	fadd	s0, s1, s0
 33f729c: bc346a60     	str	s0, [x19, x20]
 33f72a0: 8b170273     	add	x19, x19, x23
 33f72a4: eb19037f     	cmp	x27, x25
 33f72a8: 54fffb01     	b.ne	0x33f7208 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x148>
 33f72ac: f94037e0     	ldr	x0, [sp, #0x68]
 33f72b0: a9446bf9     	ldp	x25, x26, [sp, #0x40]
 33f72b4: 927ef417     	and	x23, x0, #0xfffffffffffffffc
 33f72b8: a94573fb     	ldp	x27, x28, [sp, #0x50]
 33f72bc: 910012f7     	add	x23, x23, #0x4
 33f72c0: eb1702df     	cmp	x22, x23
 33f72c4: 54fff32d     	b.le	0x33f7128 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x68>
 33f72c8: f10001df     	cmp	x14, #0x0
 33f72cc: a90573fb     	stp	x27, x28, [sp, #0x50]
 33f72d0: 91000ddb     	add	x27, x14, #0x3
 33f72d4: 9a8eb37b     	csel	x27, x27, x14, lt
 33f72d8: a9046bf9     	stp	x25, x26, [sp, #0x40]
 33f72dc: d37ef5f3     	lsl	x19, x15, #2
 33f72e0: a9406b19     	ldp	x25, x26, [x24]
 33f72e4: 9342ff72     	asr	x18, x27, #2
 33f72e8: 927ef77b     	and	x27, x27, #0xfffffffffffffffc
 33f72ec: 9b0f7e58     	mul	x24, x18, x15
 33f72f0: 9b176699     	madd	x25, x20, x23, x25
 33f72f4: 9b176aba     	madd	x26, x21, x23, x26
 33f72f8: d37ef718     	lsl	x24, x24, #2
 33f72fc: aa1a03e0     	mov	x0, x26
 33f7300: aa1203e3     	mov	x3, x18
 33f7304: aa0f03e2     	mov	x2, x15
 33f7308: aa1303e1     	mov	x1, x19
 33f730c: 97ff76c1     	bl	0x33d4e10 <_ZN2at6native12_GLOBAL__N_113multi_row_sumIfLl4ENS1_14CastLoadPolicyIffEEEESt5arrayIT_XT0_EEPKclll>
 33f7310: 1e260000     	fmov	w0, s0
 33f7314: 1e260021     	fmov	w1, s1
 33f7318: 1e260042     	fmov	w2, s2
 33f731c: d2800004     	mov	x4, #0x0                // =0
 33f7320: d2800003     	mov	x3, #0x0                // =0
 33f7324: b3407c04     	bfxil	x4, x0, #0, #32
 33f7328: 1e260060     	fmov	w0, s3
 33f732c: b3407c43     	bfxil	x3, x2, #0, #32
 33f7330: b3607c24     	bfi	x4, x1, #32, #32
 33f7334: b3607c03     	bfi	x3, x0, #32, #32
 33f7338: 53007c80     	lsr	w0, w4, #0
 33f733c: 9e670000     	fmov	d0, x0
 33f7340: eb0e037f     	cmp	x27, x14
 33f7344: 5400012a     	b.ge	0x33f7368 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x2a8>
 33f7348: 8b1a0302     	add	x2, x24, x26
 33f734c: aa1b03e1     	mov	x1, x27
 33f7350: bd400041     	ldr	s1, [x2]
 33f7354: 91000421     	add	x1, x1, #0x1
 33f7358: 8b0f0042     	add	x2, x2, x15
 33f735c: 1e212800     	fadd	s0, s0, s1
 33f7360: eb0e003f     	cmp	x1, x14
 33f7364: 54ffff61     	b.ne	0x33f7350 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x290>
 33f7368: 9e670081     	fmov	d1, x4
 33f736c: 93407c60     	sxtw	x0, w3
 33f7370: 9e670004     	fmov	d4, x0
 33f7374: bd400323     	ldr	s3, [x25]
 33f7378: 7f600422     	ushr	d2, d1, #0x20
 33f737c: 9e670061     	fmov	d1, x3
 33f7380: 910006f7     	add	x23, x23, #0x1
 33f7384: 8b15035a     	add	x26, x26, x21
 33f7388: 7f600421     	ushr	d1, d1, #0x20
 33f738c: 1e222800     	fadd	s0, s0, s2
 33f7390: 1e242800     	fadd	s0, s0, s4
 33f7394: 1e212800     	fadd	s0, s0, s1
 33f7398: 1e202860     	fadd	s0, s3, s0
 33f739c: bd000320     	str	s0, [x25]
 33f73a0: 8b140339     	add	x25, x25, x20
 33f73a4: eb1702df     	cmp	x22, x23
 33f73a8: 54fffaa1     	b.ne	0x33f72fc <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x23c>
 33f73ac: a94153f3     	ldp	x19, x20, [sp, #0x10]
 33f73b0: a9425bf5     	ldp	x21, x22, [sp, #0x20]
 33f73b4: a94363f7     	ldp	x23, x24, [sp, #0x30]
 33f73b8: a9446bf9     	ldp	x25, x26, [sp, #0x40]
 33f73bc: a94573fb     	ldp	x27, x28, [sp, #0x50]
 33f73c0: a8c77bfd     	ldp	x29, x30, [sp], #0x70
 33f73c4: d65f03c0     	ret
 33f73c8: f10001df     	cmp	x14, #0x0
 33f73cc: 91000dd2     	add	x18, x14, #0x3
 33f73d0: 9a8eb252     	csel	x18, x18, x14, lt
 33f73d4: a90573fb     	stp	x27, x28, [sp, #0x50]
 33f73d8: d37ef5f3     	lsl	x19, x15, #2
 33f73dc: 9342fe5b     	asr	x27, x18, #2
 33f73e0: a9046bf9     	stp	x25, x26, [sp, #0x40]
 33f73e4: 927ef652     	and	x18, x18, #0xfffffffffffffffc
 33f73e8: a9406717     	ldp	x23, x25, [x24]
 33f73ec: 9b0f7f78     	mul	x24, x27, x15
 33f73f0: d280001a     	mov	x26, #0x0               // =0
 33f73f4: d37ef718     	lsl	x24, x24, #2
 33f73f8: aa1903e0     	mov	x0, x25
 33f73fc: aa0f03e2     	mov	x2, x15
 33f7400: aa1303e1     	mov	x1, x19
 33f7404: aa1b03e3     	mov	x3, x27
 33f7408: 97ff7682     	bl	0x33d4e10 <_ZN2at6native12_GLOBAL__N_113multi_row_sumIfLl4ENS1_14CastLoadPolicyIffEEEESt5arrayIT_XT0_EEPKclll>
 33f740c: 1e260000     	fmov	w0, s0
 33f7410: 1e260021     	fmov	w1, s1
 33f7414: 1e260042     	fmov	w2, s2
 33f7418: d2800005     	mov	x5, #0x0                // =0
 33f741c: d2800004     	mov	x4, #0x0                // =0
 33f7420: b3407c05     	bfxil	x5, x0, #0, #32
 33f7424: 1e260060     	fmov	w0, s3
 33f7428: b3407c44     	bfxil	x4, x2, #0, #32
 33f742c: b3607c25     	bfi	x5, x1, #32, #32
 33f7430: b3607c04     	bfi	x4, x0, #32, #32
 33f7434: 53007ca0     	lsr	w0, w5, #0
 33f7438: 9e670000     	fmov	d0, x0
 33f743c: eb0e025f     	cmp	x18, x14
 33f7440: 5400014a     	b.ge	0x33f7468 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x3a8>
 33f7444: 8b190302     	add	x2, x24, x25
 33f7448: aa1203e1     	mov	x1, x18
 33f744c: d503201f     	nop
 33f7450: bd400041     	ldr	s1, [x2]
 33f7454: 91000421     	add	x1, x1, #0x1
 33f7458: 8b0f0042     	add	x2, x2, x15
 33f745c: 1e212800     	fadd	s0, s0, s1
 33f7460: eb0e003f     	cmp	x1, x14
 33f7464: 54ffff61     	b.ne	0x33f7450 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x390>
 33f7468: 9e6700a1     	fmov	d1, x5
 33f746c: 93407c80     	sxtw	x0, w4
 33f7470: 9e670004     	fmov	d4, x0
 33f7474: bd4002e3     	ldr	s3, [x23]
 33f7478: 7f600422     	ushr	d2, d1, #0x20
 33f747c: 9e670081     	fmov	d1, x4
 33f7480: 9100075a     	add	x26, x26, #0x1
 33f7484: 8b150339     	add	x25, x25, x21
 33f7488: 7f600421     	ushr	d1, d1, #0x20
 33f748c: 1e222800     	fadd	s0, s0, s2
 33f7490: 1e242800     	fadd	s0, s0, s4
 33f7494: 1e212800     	fadd	s0, s0, s1
 33f7498: 1e202860     	fadd	s0, s3, s0
 33f749c: bd0002e0     	str	s0, [x23]
 33f74a0: 8b1402f7     	add	x23, x23, x20
 33f74a4: eb16035f     	cmp	x26, x22
 33f74a8: 54fff820     	b.eq	0x33f73ac <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x2ec>
 33f74ac: 17ffffd3     	b	0x33f73f8 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x338>
 33f74b0: aa1603e4     	mov	x4, x22
 33f74b4: aa1403e2     	mov	x2, x20
 33f74b8: a94153f3     	ldp	x19, x20, [sp, #0x10]
 33f74bc: aa1503e1     	mov	x1, x21
 33f74c0: a9425bf5     	ldp	x21, x22, [sp, #0x20]
 33f74c4: aa1803e0     	mov	x0, x24
 33f74c8: a94363f7     	ldp	x23, x24, [sp, #0x30]
 33f74cc: aa0e03e3     	mov	x3, x14
 33f74d0: a8c77bfd     	ldp	x29, x30, [sp], #0x70
 33f74d4: 17ff93b7     	b	0x33dc3b0 <_ZN2at6native12_GLOBAL__N_120vectorized_inner_sumIfNS1_22InnerSumCastLoadPolicyINS_3vec6SVE12810VectorizedIfEES7_vEENS1_14CastLoadPolicyIffEENS1_19CastStoreAccumulateIffEEEEvPrPcllll>
 33f74d8: aa1603e4     	mov	x4, x22
 33f74dc: aa1403e2     	mov	x2, x20
 33f74e0: a94153f3     	ldp	x19, x20, [sp, #0x10]
 33f74e4: aa1803e0     	mov	x0, x24
 33f74e8: a9425bf5     	ldp	x21, x22, [sp, #0x20]
 33f74ec: aa0e03e3     	mov	x3, x14
 33f74f0: a94363f7     	ldp	x23, x24, [sp, #0x30]
 33f74f4: aa0f03e1     	mov	x1, x15
 33f74f8: a8c77bfd     	ldp	x29, x30, [sp], #0x70
 33f74fc: 17ffbb91     	b	0x33e6340 <_ZN2at6native12_GLOBAL__N_120vectorized_outer_sumIfNS1_22OuterSumCastLoadPolicyINS_3vec6SVE12810VectorizedIfEES7_vEENS1_14CastLoadPolicyIffEENS1_19CastStoreAccumulateIffEEEEvPrPcllll>
 33f7500: f1000edf     	cmp	x22, #0x3
 33f7504: 54fffeac     	b.gt	0x33f74d8 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x418>
 33f7508: f1000dff     	cmp	x15, #0x3
 33f750c: 54ffe0ad     	b.le	0x33f7120 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x60>
 33f7510: d2800017     	mov	x23, #0x0               // =0
 33f7514: 17ffff6b     	b	0x33f72c0 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x200>
