0000000004fdc2c0 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll>:
 4fdc2c0: a9b97bfd     	stp	x29, x30, [sp, #-0x70]!
 4fdc2c4: aa0303ee     	mov	x14, x3
 4fdc2c8: 910003fd     	mov	x29, sp
 4fdc2cc: a9403c40     	ldp	x0, x15, [x2]
 4fdc2d0: a90153f3     	stp	x19, x20, [sp, #0x10]
 4fdc2d4: a9025bf5     	stp	x21, x22, [sp, #0x20]
 4fdc2d8: aa0403f6     	mov	x22, x4
 4fdc2dc: a90363f7     	stp	x23, x24, [sp, #0x30]
 4fdc2e0: aa0103f8     	mov	x24, x1
 4fdc2e4: a9415454     	ldp	x20, x21, [x2, #0x10]
 4fdc2e8: b4000100     	cbz	x0, 0x4fdc308 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x48>
 4fdc2ec: b5000394     	cbnz	x20, 0x4fdc35c <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x9c>
 4fdc2f0: aa0f03e2     	mov	x2, x15
 4fdc2f4: aa0303f6     	mov	x22, x3
 4fdc2f8: aa1503ef     	mov	x15, x21
 4fdc2fc: aa0403ee     	mov	x14, x4
 4fdc300: aa0203f5     	mov	x21, x2
 4fdc304: aa0003f4     	mov	x20, x0
 4fdc308: f10011ff     	cmp	x15, #0x4
 4fdc30c: 54000180     	b.eq	0x4fdc33c <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x7c>
 4fdc310: f10012bf     	cmp	x21, #0x4
 4fdc314: 54001f60     	b.eq	0x4fdc700 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x440>
 4fdc318: eb0f02bf     	cmp	x21, x15
 4fdc31c: 540005ad     	b.le	0x4fdc3d0 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x110>
 4fdc320: f10002df     	cmp	x22, #0x0
 4fdc324: 5400152c     	b.gt	0x4fdc5c8 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x308>
 4fdc328: a94153f3     	ldp	x19, x20, [sp, #0x10]
 4fdc32c: a9425bf5     	ldp	x21, x22, [sp, #0x20]
 4fdc330: a94363f7     	ldp	x23, x24, [sp, #0x30]
 4fdc334: a8c77bfd     	ldp	x29, x30, [sp], #0x70
 4fdc338: d65f03c0     	ret
 4fdc33c: f1000ddf     	cmp	x14, #0x3
 4fdc340: 54001b8c     	b.gt	0x4fdc6b0 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x3f0>
 4fdc344: f10012bf     	cmp	x21, #0x4
 4fdc348: 54fffe81     	b.ne	0x4fdc318 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x58>
 4fdc34c: f1000edf     	cmp	x22, #0x3
 4fdc350: 54001c4c     	b.gt	0x4fdc6d8 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x418>
 4fdc354: d2800017     	mov	x23, #0x0               // =0
 4fdc358: 1400005a     	b	0x4fdc4c0 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x200>
 4fdc35c: f100009f     	cmp	x4, #0x0
 4fdc360: 54fffe4d     	b.le	0x4fdc328 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x68>
 4fdc364: a9402025     	ldp	x5, x8, [x1]
 4fdc368: d2800004     	mov	x4, #0x0                // =0
 4fdc36c: aa0503e7     	mov	x7, x5
 4fdc370: aa0803e6     	mov	x6, x8
 4fdc374: aa0603e3     	mov	x3, x6
 4fdc378: aa0703e1     	mov	x1, x7
 4fdc37c: d2800002     	mov	x2, #0x0                // =0
 4fdc380: f10001df     	cmp	x14, #0x0
 4fdc384: 5400014d     	b.le	0x4fdc3ac <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0xec>
 4fdc388: bd400020     	ldr	s0, [x1]
 4fdc38c: 91000442     	add	x2, x2, #0x1
 4fdc390: bd400061     	ldr	s1, [x3]
 4fdc394: 8b0f0063     	add	x3, x3, x15
 4fdc398: 1e212800     	fadd	s0, s0, s1
 4fdc39c: bd000020     	str	s0, [x1]
 4fdc3a0: 8b000021     	add	x1, x1, x0
 4fdc3a4: eb0201df     	cmp	x14, x2
 4fdc3a8: 54ffff01     	b.ne	0x4fdc388 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0xc8>
 4fdc3ac: 91000484     	add	x4, x4, #0x1
 4fdc3b0: 8b1400e7     	add	x7, x7, x20
 4fdc3b4: 8b1500c6     	add	x6, x6, x21
 4fdc3b8: eb16009f     	cmp	x4, x22
 4fdc3bc: 54fffdc1     	b.ne	0x4fdc374 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0xb4>
 4fdc3c0: 9b041685     	madd	x5, x20, x4, x5
 4fdc3c4: 9b0422a4     	madd	x4, x21, x4, x8
 4fdc3c8: a9001305     	stp	x5, x4, [x24]
 4fdc3cc: 17ffffd7     	b	0x4fdc328 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x68>
 4fdc3d0: f1000edf     	cmp	x22, #0x3
 4fdc3d4: 54fffc0d     	b.le	0x4fdc354 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x94>
 4fdc3d8: a90573fb     	stp	x27, x28, [sp, #0x50]
 4fdc3dc: d10012c0     	sub	x0, x22, #0x4
 4fdc3e0: d37ef697     	lsl	x23, x20, #2
 4fdc3e4: a9407312     	ldp	x18, x28, [x24]
 4fdc3e8: a9046bf9     	stp	x25, x26, [sp, #0x40]
 4fdc3ec: 927ef419     	and	x25, x0, #0xfffffffffffffffc
 4fdc3f0: 91001339     	add	x25, x25, #0x4
 4fdc3f4: d37ef6ba     	lsl	x26, x21, #2
 4fdc3f8: d280001b     	mov	x27, #0x0               // =0
 4fdc3fc: f90037e0     	str	x0, [sp, #0x68]
 4fdc400: 8b140653     	add	x19, x18, x20, lsl #1
 4fdc404: d503201f     	nop
 4fdc408: aa0f03e1     	mov	x1, x15
 4fdc40c: aa1c03e0     	mov	x0, x28
 4fdc410: aa0e03e3     	mov	x3, x14
 4fdc414: aa1503e2     	mov	x2, x21
 4fdc418: 97ff7cee     	bl	0x4fbb7d0 <_ZN2at6native12_GLOBAL__N_113multi_row_sumIfLl4ENS1_14CastLoadPolicyIffEEEESt5arrayIT_XT0_EEPKclll>
 4fdc41c: 1e260001     	fmov	w1, s0
 4fdc420: 1e260024     	fmov	w4, s1
 4fdc424: d2800003     	mov	x3, #0x0                // =0
 4fdc428: bd400244     	ldr	s4, [x18]
 4fdc42c: 1e260045     	fmov	w5, s2
 4fdc430: d2800002     	mov	x2, #0x0                // =0
 4fdc434: 9100137b     	add	x27, x27, #0x4
 4fdc438: b3407c23     	bfxil	x3, x1, #0, #32
 4fdc43c: 1e260061     	fmov	w1, s3
 4fdc440: 8b1a039c     	add	x28, x28, x26
 4fdc444: b3607c83     	bfi	x3, x4, #32, #32
 4fdc448: 9e670060     	fmov	d0, x3
 4fdc44c: b3407ca2     	bfxil	x2, x5, #0, #32
 4fdc450: 93407c60     	sxtw	x0, w3
 4fdc454: 9e670002     	fmov	d2, x0
 4fdc458: 7f600401     	ushr	d1, d0, #0x20
 4fdc45c: b3607c22     	bfi	x2, x1, #32, #32
 4fdc460: 1e222884     	fadd	s4, s4, s2
 4fdc464: 9e670040     	fmov	d0, x2
 4fdc468: 93407c40     	sxtw	x0, w2
 4fdc46c: 9e670003     	fmov	d3, x0
 4fdc470: 7f600400     	ushr	d0, d0, #0x20
 4fdc474: bd000244     	str	s4, [x18]
 4fdc478: bc746a42     	ldr	s2, [x18, x20]
 4fdc47c: 1e212841     	fadd	s1, s2, s1
 4fdc480: bc346a41     	str	s1, [x18, x20]
 4fdc484: 8b170252     	add	x18, x18, x23
 4fdc488: bd400261     	ldr	s1, [x19]
 4fdc48c: 1e232821     	fadd	s1, s1, s3
 4fdc490: bd000261     	str	s1, [x19]
 4fdc494: bc746a61     	ldr	s1, [x19, x20]
 4fdc498: 1e202820     	fadd	s0, s1, s0
 4fdc49c: bc346a60     	str	s0, [x19, x20]
 4fdc4a0: 8b170273     	add	x19, x19, x23
 4fdc4a4: eb1b033f     	cmp	x25, x27
 4fdc4a8: 54fffb01     	b.ne	0x4fdc408 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x148>
 4fdc4ac: f94037e0     	ldr	x0, [sp, #0x68]
 4fdc4b0: a9446bf9     	ldp	x25, x26, [sp, #0x40]
 4fdc4b4: 927ef417     	and	x23, x0, #0xfffffffffffffffc
 4fdc4b8: a94573fb     	ldp	x27, x28, [sp, #0x50]
 4fdc4bc: 910012f7     	add	x23, x23, #0x4
 4fdc4c0: eb1702df     	cmp	x22, x23
 4fdc4c4: 54fff32d     	b.le	0x4fdc328 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x68>
 4fdc4c8: f10001df     	cmp	x14, #0x0
 4fdc4cc: a90573fb     	stp	x27, x28, [sp, #0x50]
 4fdc4d0: 91000ddb     	add	x27, x14, #0x3
 4fdc4d4: 9a8eb37b     	csel	x27, x27, x14, lt
 4fdc4d8: a9046bf9     	stp	x25, x26, [sp, #0x40]
 4fdc4dc: d37ef5f3     	lsl	x19, x15, #2
 4fdc4e0: a9406b19     	ldp	x25, x26, [x24]
 4fdc4e4: 9342ff72     	asr	x18, x27, #2
 4fdc4e8: 927ef77b     	and	x27, x27, #0xfffffffffffffffc
 4fdc4ec: 9b0f7e58     	mul	x24, x18, x15
 4fdc4f0: 9b176699     	madd	x25, x20, x23, x25
 4fdc4f4: 9b176aba     	madd	x26, x21, x23, x26
 4fdc4f8: d37ef718     	lsl	x24, x24, #2
 4fdc4fc: aa1a03e0     	mov	x0, x26
 4fdc500: aa1203e3     	mov	x3, x18
 4fdc504: aa0f03e2     	mov	x2, x15
 4fdc508: aa1303e1     	mov	x1, x19
 4fdc50c: 97ff7cb1     	bl	0x4fbb7d0 <_ZN2at6native12_GLOBAL__N_113multi_row_sumIfLl4ENS1_14CastLoadPolicyIffEEEESt5arrayIT_XT0_EEPKclll>
 4fdc510: 1e260000     	fmov	w0, s0
 4fdc514: 1e260021     	fmov	w1, s1
 4fdc518: 1e260042     	fmov	w2, s2
 4fdc51c: d2800004     	mov	x4, #0x0                // =0
 4fdc520: d2800003     	mov	x3, #0x0                // =0
 4fdc524: b3407c04     	bfxil	x4, x0, #0, #32
 4fdc528: 1e260060     	fmov	w0, s3
 4fdc52c: b3407c43     	bfxil	x3, x2, #0, #32
 4fdc530: b3607c24     	bfi	x4, x1, #32, #32
 4fdc534: b3607c03     	bfi	x3, x0, #32, #32
 4fdc538: 53007c80     	lsr	w0, w4, #0
 4fdc53c: 9e670000     	fmov	d0, x0
 4fdc540: eb0e037f     	cmp	x27, x14
 4fdc544: 5400012a     	b.ge	0x4fdc568 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x2a8>
 4fdc548: 8b1a0302     	add	x2, x24, x26
 4fdc54c: aa1b03e1     	mov	x1, x27
 4fdc550: bd400041     	ldr	s1, [x2]
 4fdc554: 91000421     	add	x1, x1, #0x1
 4fdc558: 8b0f0042     	add	x2, x2, x15
 4fdc55c: 1e212800     	fadd	s0, s0, s1
 4fdc560: eb0e003f     	cmp	x1, x14
 4fdc564: 54ffff61     	b.ne	0x4fdc550 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x290>
 4fdc568: 9e670081     	fmov	d1, x4
 4fdc56c: 93407c60     	sxtw	x0, w3
 4fdc570: 9e670004     	fmov	d4, x0
 4fdc574: bd400323     	ldr	s3, [x25]
 4fdc578: 7f600422     	ushr	d2, d1, #0x20
 4fdc57c: 9e670061     	fmov	d1, x3
 4fdc580: 910006f7     	add	x23, x23, #0x1
 4fdc584: 8b15035a     	add	x26, x26, x21
 4fdc588: 7f600421     	ushr	d1, d1, #0x20
 4fdc58c: 1e222800     	fadd	s0, s0, s2
 4fdc590: 1e242800     	fadd	s0, s0, s4
 4fdc594: 1e212800     	fadd	s0, s0, s1
 4fdc598: 1e202860     	fadd	s0, s3, s0
 4fdc59c: bd000320     	str	s0, [x25]
 4fdc5a0: 8b140339     	add	x25, x25, x20
 4fdc5a4: eb1702df     	cmp	x22, x23
 4fdc5a8: 54fffaa1     	b.ne	0x4fdc4fc <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x23c>
 4fdc5ac: a94153f3     	ldp	x19, x20, [sp, #0x10]
 4fdc5b0: a9425bf5     	ldp	x21, x22, [sp, #0x20]
 4fdc5b4: a94363f7     	ldp	x23, x24, [sp, #0x30]
 4fdc5b8: a9446bf9     	ldp	x25, x26, [sp, #0x40]
 4fdc5bc: a94573fb     	ldp	x27, x28, [sp, #0x50]
 4fdc5c0: a8c77bfd     	ldp	x29, x30, [sp], #0x70
 4fdc5c4: d65f03c0     	ret
 4fdc5c8: f10001df     	cmp	x14, #0x0
 4fdc5cc: 91000dd2     	add	x18, x14, #0x3
 4fdc5d0: 9a8eb252     	csel	x18, x18, x14, lt
 4fdc5d4: a90573fb     	stp	x27, x28, [sp, #0x50]
 4fdc5d8: d37ef5f3     	lsl	x19, x15, #2
 4fdc5dc: 9342fe5b     	asr	x27, x18, #2
 4fdc5e0: a9046bf9     	stp	x25, x26, [sp, #0x40]
 4fdc5e4: 927ef652     	and	x18, x18, #0xfffffffffffffffc
 4fdc5e8: a9406717     	ldp	x23, x25, [x24]
 4fdc5ec: 9b0f7f78     	mul	x24, x27, x15
 4fdc5f0: d280001a     	mov	x26, #0x0               // =0
 4fdc5f4: d37ef718     	lsl	x24, x24, #2
 4fdc5f8: aa1903e0     	mov	x0, x25
 4fdc5fc: aa0f03e2     	mov	x2, x15
 4fdc600: aa1303e1     	mov	x1, x19
 4fdc604: aa1b03e3     	mov	x3, x27
 4fdc608: 97ff7c72     	bl	0x4fbb7d0 <_ZN2at6native12_GLOBAL__N_113multi_row_sumIfLl4ENS1_14CastLoadPolicyIffEEEESt5arrayIT_XT0_EEPKclll>
 4fdc60c: 1e260000     	fmov	w0, s0
 4fdc610: 1e260021     	fmov	w1, s1
 4fdc614: 1e260042     	fmov	w2, s2
 4fdc618: d2800005     	mov	x5, #0x0                // =0
 4fdc61c: d2800004     	mov	x4, #0x0                // =0
 4fdc620: b3407c05     	bfxil	x5, x0, #0, #32
 4fdc624: 1e260060     	fmov	w0, s3
 4fdc628: b3407c44     	bfxil	x4, x2, #0, #32
 4fdc62c: b3607c25     	bfi	x5, x1, #32, #32
 4fdc630: b3607c04     	bfi	x4, x0, #32, #32
 4fdc634: 53007ca0     	lsr	w0, w5, #0
 4fdc638: 9e670000     	fmov	d0, x0
 4fdc63c: eb0e025f     	cmp	x18, x14
 4fdc640: 5400014a     	b.ge	0x4fdc668 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x3a8>
 4fdc644: 8b190302     	add	x2, x24, x25
 4fdc648: aa1203e1     	mov	x1, x18
 4fdc64c: d503201f     	nop
 4fdc650: bd400041     	ldr	s1, [x2]
 4fdc654: 91000421     	add	x1, x1, #0x1
 4fdc658: 8b0f0042     	add	x2, x2, x15
 4fdc65c: 1e212800     	fadd	s0, s0, s1
 4fdc660: eb0e003f     	cmp	x1, x14
 4fdc664: 54ffff61     	b.ne	0x4fdc650 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x390>
 4fdc668: 9e6700a1     	fmov	d1, x5
 4fdc66c: 93407c80     	sxtw	x0, w4
 4fdc670: 9e670004     	fmov	d4, x0
 4fdc674: bd4002e3     	ldr	s3, [x23]
 4fdc678: 7f600422     	ushr	d2, d1, #0x20
 4fdc67c: 9e670081     	fmov	d1, x4
 4fdc680: 9100075a     	add	x26, x26, #0x1
 4fdc684: 8b150339     	add	x25, x25, x21
 4fdc688: 7f600421     	ushr	d1, d1, #0x20
 4fdc68c: 1e222800     	fadd	s0, s0, s2
 4fdc690: 1e242800     	fadd	s0, s0, s4
 4fdc694: 1e212800     	fadd	s0, s0, s1
 4fdc698: 1e202860     	fadd	s0, s3, s0
 4fdc69c: bd0002e0     	str	s0, [x23]
 4fdc6a0: 8b1402f7     	add	x23, x23, x20
 4fdc6a4: eb16035f     	cmp	x26, x22
 4fdc6a8: 54fff820     	b.eq	0x4fdc5ac <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x2ec>
 4fdc6ac: 17ffffd3     	b	0x4fdc5f8 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x338>
 4fdc6b0: aa1603e4     	mov	x4, x22
 4fdc6b4: aa1403e2     	mov	x2, x20
 4fdc6b8: a94153f3     	ldp	x19, x20, [sp, #0x10]
 4fdc6bc: aa1503e1     	mov	x1, x21
 4fdc6c0: a9425bf5     	ldp	x21, x22, [sp, #0x20]
 4fdc6c4: aa1803e0     	mov	x0, x24
 4fdc6c8: a94363f7     	ldp	x23, x24, [sp, #0x30]
 4fdc6cc: aa0e03e3     	mov	x3, x14
 4fdc6d0: a8c77bfd     	ldp	x29, x30, [sp], #0x70
 4fdc6d4: 17ff9813     	b	0x4fc2720 <_ZN2at6native12_GLOBAL__N_120vectorized_inner_sumIfNS1_22InnerSumCastLoadPolicyINS_3vec7DEFAULT10VectorizedIfEES7_vEENS1_14CastLoadPolicyIffEENS1_19CastStoreAccumulateIffEEEEvPrPcllll>
 4fdc6d8: aa1603e4     	mov	x4, x22
 4fdc6dc: aa1403e2     	mov	x2, x20
 4fdc6e0: a94153f3     	ldp	x19, x20, [sp, #0x10]
 4fdc6e4: aa1803e0     	mov	x0, x24
 4fdc6e8: a9425bf5     	ldp	x21, x22, [sp, #0x20]
 4fdc6ec: aa0e03e3     	mov	x3, x14
 4fdc6f0: a94363f7     	ldp	x23, x24, [sp, #0x30]
 4fdc6f4: aa0f03e1     	mov	x1, x15
 4fdc6f8: a8c77bfd     	ldp	x29, x30, [sp], #0x70
 4fdc6fc: 17ffbea9     	b	0x4fcc1a0 <_ZN2at6native12_GLOBAL__N_120vectorized_outer_sumIfNS1_22OuterSumCastLoadPolicyINS_3vec7DEFAULT10VectorizedIfEES7_vEENS1_14CastLoadPolicyIffEENS1_19CastStoreAccumulateIffEEEEvPrPcllll>
 4fdc700: f1000edf     	cmp	x22, #0x3
 4fdc704: 54fffeac     	b.gt	0x4fdc6d8 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x418>
 4fdc708: f1000dff     	cmp	x15, #0x3
 4fdc70c: 54ffe0ad     	b.le	0x4fdc320 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x60>
 4fdc710: d2800017     	mov	x23, #0x0               // =0
 4fdc714: 17ffff6b     	b	0x4fdc4c0 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x200>
