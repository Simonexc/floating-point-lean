0000000004fc2720 <_ZN2at6native12_GLOBAL__N_120vectorized_inner_sumIfNS1_22InnerSumCastLoadPolicyINS_3vec7DEFAULT10VectorizedIfEES7_vEENS1_14CastLoadPolicyIffEENS1_19CastStoreAccumulateIffEEEEvPrPcllll>:
 4fc2720: f100009f     	cmp	x4, #0x0
 4fc2724: 5400004c     	b.gt	0x4fc272c <_ZN2at6native12_GLOBAL__N_120vectorized_inner_sumIfNS1_22InnerSumCastLoadPolicyINS_3vec7DEFAULT10VectorizedIfEES7_vEENS1_14CastLoadPolicyIffEENS1_19CastStoreAccumulateIffEEEEvPrPcllll+0xc>
 4fc2728: d65f03c0     	ret
 4fc272c: f100007f     	cmp	x3, #0x0
 4fc2730: 91007c68     	add	x8, x3, #0x1f
 4fc2734: 9a83b108     	csel	x8, x8, x3, lt
 4fc2738: 91000c71     	add	x17, x3, #0x3
 4fc273c: 9a83b231     	csel	x17, x17, x3, lt
 4fc2740: a9b67bfd     	stp	x29, x30, [sp, #-0xa0]!
 4fc2744: 9345fd08     	asr	x8, x8, #5
 4fc2748: 9342fe31     	asr	x17, x17, #2
 4fc274c: 910003fd     	mov	x29, sp
 4fc2750: d37df11e     	lsl	x30, x8, #3
 4fc2754: d1000a25     	sub	x5, x17, #0x2
 4fc2758: a9401c10     	ldp	x16, x7, [x0]
 4fc275c: cb1e00a5     	sub	x5, x5, x30
 4fc2760: 91000bc6     	add	x6, x30, #0x2
 4fc2764: a90153f3     	stp	x19, x20, [sp, #0x10]
 4fc2768: d341fcaf     	lsr	x15, x5, #1
 4fc276c: 8b0809ef     	add	x15, x15, x8, lsl #2
 4fc2770: 927ff8a5     	and	x5, x5, #0xfffffffffffffffe
 4fc2774: 910005ef     	add	x15, x15, #0x1
 4fc2778: 8b0600ae     	add	x14, x5, x6
 4fc277c: 910007d3     	add	x19, x30, #0x1
 4fc2780: 8b081cea     	add	x10, x7, x8, lsl #7
 4fc2784: d37be9ef     	lsl	x15, x15, #5
 4fc2788: 8b0308eb     	add	x11, x7, x3, lsl #2
 4fc278c: d2800012     	mov	x18, #0x0               // =0
 4fc2790: 6d0227e8     	stp	d8, d9, [sp, #0x20]
 4fc2794: 6d032fea     	stp	d10, d11, [sp, #0x30]
 4fc2798: 6d0437ec     	stp	d12, d13, [sp, #0x40]
 4fc279c: 6d053fee     	stp	d14, d15, [sp, #0x50]
 4fc27a0: f1017c7f     	cmp	x3, #0x5f
 4fc27a4: 54001fad     	b.le	0x4fc2b98 <_ZN2at6native12_GLOBAL__N_120vectorized_inner_sumIfNS1_22InnerSumCastLoadPolicyINS_3vec7DEFAULT10VectorizedIfEES7_vEENS1_14CastLoadPolicyIffEENS1_19CastStoreAccumulateIffEEEEvPrPcllll+0x478>
 4fc27a8: d1000505     	sub	x5, x8, #0x1
 4fc27ac: 52800800     	mov	w0, #0x40               // =64
 4fc27b0: dac010a5     	clz	x5, x5
 4fc27b4: 4b050000     	sub	w0, w0, w5
 4fc27b8: 71004c1f     	cmp	w0, #0x13
 4fc27bc: 5400222d     	b.le	0x4fc2c00 <_ZN2at6native12_GLOBAL__N_120vectorized_inner_sumIfNS1_22InnerSumCastLoadPolicyINS_3vec7DEFAULT10VectorizedIfEES7_vEENS1_14CastLoadPolicyIffEENS1_19CastStoreAccumulateIffEEEEvPrPcllll+0x4e0>
 4fc27c0: 93427c00     	sbfx	x0, x0, #2, #30
 4fc27c4: 52800029     	mov	w9, #0x1                // =1
 4fc27c8: 2a0003ed     	mov	w13, w0
 4fc27cc: 1ac02129     	lsl	w9, w9, w0
 4fc27d0: 93407d29     	sxtw	x9, w9
 4fc27d4: d100052c     	sub	x12, x9, #0x1
 4fc27d8: eb09011f     	cmp	x8, x9
 4fc27dc: 5400232b     	b.lt	0x4fc2c40 <_ZN2at6native12_GLOBAL__N_120vectorized_inner_sumIfNS1_22InnerSumCastLoadPolicyINS_3vec7DEFAULT10VectorizedIfEES7_vEENS1_14CastLoadPolicyIffEENS1_19CastStoreAccumulateIffEEEEvPrPcllll+0x520>
 4fc27e0: 4f00040a     	movi	v10.4s, #0x0
 4fc27e4: d37ff800     	lsl	x0, x0, #1
 4fc27e8: d379e134     	lsl	x20, x9, #7
 4fc27ec: aa0903e6     	mov	x6, x9
 4fc27f0: 8b1400e5     	add	x5, x7, x20
 4fc27f4: 9acd218d     	lsl	x13, x12, x13
 4fc27f8: 9ac0218c     	lsl	x12, x12, x0
 4fc27fc: d2800000     	mov	x0, #0x0                // =0
 4fc2800: 4eaa1d5e     	mov	v30.16b, v10.16b
 4fc2804: 4eaa1d5f     	mov	v31.16b, v10.16b
 4fc2808: 4eaa1d49     	mov	v9.16b, v10.16b
 4fc280c: 4eaa1d5d     	mov	v29.16b, v10.16b
 4fc2810: 4eaa1d5a     	mov	v26.16b, v10.16b
 4fc2814: 4eaa1d5c     	mov	v28.16b, v10.16b
 4fc2818: 4eaa1d5b     	mov	v27.16b, v10.16b
 4fc281c: 4eaa1d48     	mov	v8.16b, v10.16b
 4fc2820: 4eaa1d56     	mov	v22.16b, v10.16b
 4fc2824: 4eaa1d57     	mov	v23.16b, v10.16b
 4fc2828: 4eaa1d58     	mov	v24.16b, v10.16b
 4fc282c: 4eaa1d4b     	mov	v11.16b, v10.16b
 4fc2830: 4eaa1d55     	mov	v21.16b, v10.16b
 4fc2834: 4eaa1d54     	mov	v20.16b, v10.16b
 4fc2838: 4eaa1d59     	mov	v25.16b, v10.16b
 4fc283c: 4eaa1d4c     	mov	v12.16b, v10.16b
 4fc2840: 4eaa1d53     	mov	v19.16b, v10.16b
 4fc2844: 4eaa1d52     	mov	v18.16b, v10.16b
 4fc2848: 4eaa1d51     	mov	v17.16b, v10.16b
 4fc284c: 4eaa1d50     	mov	v16.16b, v10.16b
 4fc2850: 4eaa1d4f     	mov	v15.16b, v10.16b
 4fc2854: 4eaa1d4e     	mov	v14.16b, v10.16b
 4fc2858: 4eaa1d4d     	mov	v13.16b, v10.16b
 4fc285c: d503201f     	nop
 4fc2860: 4f000400     	movi	v0.4s, #0x0
 4fc2864: 8b001ce0     	add	x0, x7, x0, lsl #7
 4fc2868: ad035beb     	stp	q11, q22, [sp, #0x60]
 4fc286c: ad042bf5     	stp	q21, q10, [sp, #0x80]
 4fc2870: 4ea01c07     	mov	v7.16b, v0.16b
 4fc2874: 4ea01c06     	mov	v6.16b, v0.16b
 4fc2878: 4ea01c05     	mov	v5.16b, v0.16b
 4fc287c: 4ea01c04     	mov	v4.16b, v0.16b
 4fc2880: 4ea01c03     	mov	v3.16b, v0.16b
 4fc2884: 4ea01c02     	mov	v2.16b, v0.16b
 4fc2888: 4ea01c01     	mov	v1.16b, v0.16b
 4fc288c: d503201f     	nop
 4fc2890: ad402c0a     	ldp	q10, q11, [x0]
 4fc2894: ad425416     	ldp	q22, q21, [x0, #0x40]
 4fc2898: 91020000     	add	x0, x0, #0x80
 4fc289c: 4e2ad421     	fadd	v1.4s, v1.4s, v10.4s
 4fc28a0: 3cda000a     	ldur	q10, [x0, #-0x60]
 4fc28a4: 4e2bd442     	fadd	v2.4s, v2.4s, v11.4s
 4fc28a8: 3cde000b     	ldur	q11, [x0, #-0x20]
 4fc28ac: 4e2ad463     	fadd	v3.4s, v3.4s, v10.4s
 4fc28b0: 3cdb000a     	ldur	q10, [x0, #-0x50]
 4fc28b4: 4e36d4a5     	fadd	v5.4s, v5.4s, v22.4s
 4fc28b8: 4e35d4c6     	fadd	v6.4s, v6.4s, v21.4s
 4fc28bc: 4e2ad484     	fadd	v4.4s, v4.4s, v10.4s
 4fc28c0: 3cdf000a     	ldur	q10, [x0, #-0x10]
 4fc28c4: 4e2bd4e7     	fadd	v7.4s, v7.4s, v11.4s
 4fc28c8: 4e2ad400     	fadd	v0.4s, v0.4s, v10.4s
 4fc28cc: eb05001f     	cmp	x0, x5
 4fc28d0: 54fffe01     	b.ne	0x4fc2890 <_ZN2at6native12_GLOBAL__N_120vectorized_inner_sumIfNS1_22InnerSumCastLoadPolicyINS_3vec7DEFAULT10VectorizedIfEES7_vEENS1_14CastLoadPolicyIffEENS1_19CastStoreAccumulateIffEEEEvPrPcllll+0x170>
 4fc28d4: ad435beb     	ldp	q11, q22, [sp, #0x60]
 4fc28d8: aa0603e0     	mov	x0, x6
 4fc28dc: ad442bf5     	ldp	q21, q10, [sp, #0x80]
 4fc28e0: 4e21d5ad     	fadd	v13.4s, v13.4s, v1.4s
 4fc28e4: 4e22d5ce     	fadd	v14.4s, v14.4s, v2.4s
 4fc28e8: 4e23d5ef     	fadd	v15.4s, v15.4s, v3.4s
 4fc28ec: 4e24d610     	fadd	v16.4s, v16.4s, v4.4s
 4fc28f0: 4e25d631     	fadd	v17.4s, v17.4s, v5.4s
 4fc28f4: 4e26d652     	fadd	v18.4s, v18.4s, v6.4s
 4fc28f8: 4e27d673     	fadd	v19.4s, v19.4s, v7.4s
 4fc28fc: 4e20d58c     	fadd	v12.4s, v12.4s, v0.4s
 4fc2900: ea0601bf     	tst	x13, x6
 4fc2904: 54000461     	b.ne	0x4fc2990 <_ZN2at6native12_GLOBAL__N_120vectorized_inner_sumIfNS1_22InnerSumCastLoadPolicyINS_3vec7DEFAULT10VectorizedIfEES7_vEENS1_14CastLoadPolicyIffEENS1_19CastStoreAccumulateIffEEEEvPrPcllll+0x270>
 4fc2908: 4e2dd739     	fadd	v25.4s, v25.4s, v13.4s
 4fc290c: 4e2ed694     	fadd	v20.4s, v20.4s, v14.4s
 4fc2910: 4e2fd6b5     	fadd	v21.4s, v21.4s, v15.4s
 4fc2914: 4e30d56b     	fadd	v11.4s, v11.4s, v16.4s
 4fc2918: 4e31d718     	fadd	v24.4s, v24.4s, v17.4s
 4fc291c: 4e32d6f7     	fadd	v23.4s, v23.4s, v18.4s
 4fc2920: 4e33d6d6     	fadd	v22.4s, v22.4s, v19.4s
 4fc2924: 4e2cd508     	fadd	v8.4s, v8.4s, v12.4s
 4fc2928: ea06019f     	tst	x12, x6
 4fc292c: 54001241     	b.ne	0x4fc2b74 <_ZN2at6native12_GLOBAL__N_120vectorized_inner_sumIfNS1_22InnerSumCastLoadPolicyINS_3vec7DEFAULT10VectorizedIfEES7_vEENS1_14CastLoadPolicyIffEENS1_19CastStoreAccumulateIffEEEEvPrPcllll+0x454>
 4fc2930: 4e28d79c     	fadd	v28.4s, v28.4s, v8.4s
 4fc2934: 4f000408     	movi	v8.4s, #0x0
 4fc2938: 4e39d77b     	fadd	v27.4s, v27.4s, v25.4s
 4fc293c: 4e34d54a     	fadd	v10.4s, v10.4s, v20.4s
 4fc2940: 4e35d75a     	fadd	v26.4s, v26.4s, v21.4s
 4fc2944: 4e2bd7bd     	fadd	v29.4s, v29.4s, v11.4s
 4fc2948: 4e38d529     	fadd	v9.4s, v9.4s, v24.4s
 4fc294c: 4e37d7ff     	fadd	v31.4s, v31.4s, v23.4s
 4fc2950: 4e36d7de     	fadd	v30.4s, v30.4s, v22.4s
 4fc2954: 4ea81d17     	mov	v23.16b, v8.16b
 4fc2958: 4ea81d16     	mov	v22.16b, v8.16b
 4fc295c: 4ea81d18     	mov	v24.16b, v8.16b
 4fc2960: 4ea81d0b     	mov	v11.16b, v8.16b
 4fc2964: 4ea81d15     	mov	v21.16b, v8.16b
 4fc2968: 4ea81d14     	mov	v20.16b, v8.16b
 4fc296c: 4ea81d19     	mov	v25.16b, v8.16b
 4fc2970: 4ea81d0c     	mov	v12.16b, v8.16b
 4fc2974: 4ea81d13     	mov	v19.16b, v8.16b
 4fc2978: 4ea81d12     	mov	v18.16b, v8.16b
 4fc297c: 4ea81d11     	mov	v17.16b, v8.16b
 4fc2980: 4ea81d10     	mov	v16.16b, v8.16b
 4fc2984: 4ea81d0f     	mov	v15.16b, v8.16b
 4fc2988: 4ea81d0e     	mov	v14.16b, v8.16b
 4fc298c: 4ea81d0d     	mov	v13.16b, v8.16b
 4fc2990: 8b060126     	add	x6, x9, x6
 4fc2994: 8b1400a5     	add	x5, x5, x20
 4fc2998: eb06011f     	cmp	x8, x6
 4fc299c: 54fff62a     	b.ge	0x4fc2860 <_ZN2at6native12_GLOBAL__N_120vectorized_inner_sumIfNS1_22InnerSumCastLoadPolicyINS_3vec7DEFAULT10VectorizedIfEES7_vEENS1_14CastLoadPolicyIffEENS1_19CastStoreAccumulateIffEEEEvPrPcllll+0x140>
 4fc29a0: 4ebc1f80     	mov	v0.16b, v28.16b
 4fc29a4: 4eaa1d5c     	mov	v28.16b, v10.16b
 4fc29a8: 4ea01c0a     	mov	v10.16b, v0.16b
 4fc29ac: eb00011f     	cmp	x8, x0
 4fc29b0: 5400136d     	b.le	0x4fc2c1c <_ZN2at6native12_GLOBAL__N_120vectorized_inner_sumIfNS1_22InnerSumCastLoadPolicyINS_3vec7DEFAULT10VectorizedIfEES7_vEENS1_14CastLoadPolicyIffEENS1_19CastStoreAccumulateIffEEEEvPrPcllll+0x4fc>
 4fc29b4: 4f000403     	movi	v3.4s, #0x0
 4fc29b8: 8b001ce0     	add	x0, x7, x0, lsl #7
 4fc29bc: ad035beb     	stp	q11, q22, [sp, #0x60]
 4fc29c0: ad0473f5     	stp	q21, q28, [sp, #0x80]
 4fc29c4: 4ea31c67     	mov	v7.16b, v3.16b
 4fc29c8: 4ea31c66     	mov	v6.16b, v3.16b
 4fc29cc: 4ea31c65     	mov	v5.16b, v3.16b
 4fc29d0: 4ea31c62     	mov	v2.16b, v3.16b
 4fc29d4: 4ea31c64     	mov	v4.16b, v3.16b
 4fc29d8: 4ea31c61     	mov	v1.16b, v3.16b
 4fc29dc: 4ea31c60     	mov	v0.16b, v3.16b
 4fc29e0: ad40540b     	ldp	q11, q21, [x0]
 4fc29e4: ad42581c     	ldp	q28, q22, [x0, #0x40]
 4fc29e8: 91020000     	add	x0, x0, #0x80
 4fc29ec: 4e2bd400     	fadd	v0.4s, v0.4s, v11.4s
 4fc29f0: 3cda000b     	ldur	q11, [x0, #-0x60]
 4fc29f4: 4e35d421     	fadd	v1.4s, v1.4s, v21.4s
 4fc29f8: 3cde0015     	ldur	q21, [x0, #-0x20]
 4fc29fc: 4e2bd484     	fadd	v4.4s, v4.4s, v11.4s
 4fc2a00: 3cdb000b     	ldur	q11, [x0, #-0x50]
 4fc2a04: 4e3cd4a5     	fadd	v5.4s, v5.4s, v28.4s
 4fc2a08: 4e36d4c6     	fadd	v6.4s, v6.4s, v22.4s
 4fc2a0c: 4e2bd442     	fadd	v2.4s, v2.4s, v11.4s
 4fc2a10: 3cdf000b     	ldur	q11, [x0, #-0x10]
 4fc2a14: 4e35d4e7     	fadd	v7.4s, v7.4s, v21.4s
 4fc2a18: 4e2bd463     	fadd	v3.4s, v3.4s, v11.4s
 4fc2a1c: eb00015f     	cmp	x10, x0
 4fc2a20: 54fffe01     	b.ne	0x4fc29e0 <_ZN2at6native12_GLOBAL__N_120vectorized_inner_sumIfNS1_22InnerSumCastLoadPolicyINS_3vec7DEFAULT10VectorizedIfEES7_vEENS1_14CastLoadPolicyIffEENS1_19CastStoreAccumulateIffEEEEvPrPcllll+0x2c0>
 4fc2a24: ad435beb     	ldp	q11, q22, [sp, #0x60]
 4fc2a28: ad4473f5     	ldp	q21, q28, [sp, #0x80]
 4fc2a2c: 8b0701e5     	add	x5, x15, x7
 4fc2a30: 4e2dd400     	fadd	v0.4s, v0.4s, v13.4s
 4fc2a34: aa0a03e0     	mov	x0, x10
 4fc2a38: 4e2ed42d     	fadd	v13.4s, v1.4s, v14.4s
 4fc2a3c: 4e2fd484     	fadd	v4.4s, v4.4s, v15.4s
 4fc2a40: 4e30d44e     	fadd	v14.4s, v2.4s, v16.4s
 4fc2a44: 4e31d4af     	fadd	v15.4s, v5.4s, v17.4s
 4fc2a48: 4e32d4c6     	fadd	v6.4s, v6.4s, v18.4s
 4fc2a4c: 4e33d4e2     	fadd	v2.4s, v7.4s, v19.4s
 4fc2a50: 4e2cd461     	fadd	v1.4s, v3.4s, v12.4s
 4fc2a54: 4e2bd5c5     	fadd	v5.4s, v14.4s, v11.4s
 4fc2a58: 4e39d400     	fadd	v0.4s, v0.4s, v25.4s
 4fc2a5c: 4e37d4cb     	fadd	v11.4s, v6.4s, v23.4s
 4fc2a60: 4e28d421     	fadd	v1.4s, v1.4s, v8.4s
 4fc2a64: 4e34d5a3     	fadd	v3.4s, v13.4s, v20.4s
 4fc2a68: 4e35d484     	fadd	v4.4s, v4.4s, v21.4s
 4fc2a6c: 4e38d5e7     	fadd	v7.4s, v15.4s, v24.4s
 4fc2a70: 4e36d442     	fadd	v2.4s, v2.4s, v22.4s
 4fc2a74: 4e3bd400     	fadd	v0.4s, v0.4s, v27.4s
 4fc2a78: 4e3cd463     	fadd	v3.4s, v3.4s, v28.4s
 4fc2a7c: 4e3ad486     	fadd	v6.4s, v4.4s, v26.4s
 4fc2a80: 4e3dd4a5     	fadd	v5.4s, v5.4s, v29.4s
 4fc2a84: 4e29d4e7     	fadd	v7.4s, v7.4s, v9.4s
 4fc2a88: 4e3fd568     	fadd	v8.4s, v11.4s, v31.4s
 4fc2a8c: 4e3ed442     	fadd	v2.4s, v2.4s, v30.4s
 4fc2a90: 4e2ad421     	fadd	v1.4s, v1.4s, v10.4s
 4fc2a94: eb13023f     	cmp	x17, x19
 4fc2a98: 54000bed     	b.le	0x4fc2c14 <_ZN2at6native12_GLOBAL__N_120vectorized_inner_sumIfNS1_22InnerSumCastLoadPolicyINS_3vec7DEFAULT10VectorizedIfEES7_vEENS1_14CastLoadPolicyIffEENS1_19CastStoreAccumulateIffEEEEvPrPcllll+0x4f4>
 4fc2a9c: d503201f     	nop
 4fc2aa0: ad401009     	ldp	q9, q4, [x0]
 4fc2aa4: 91008000     	add	x0, x0, #0x20
 4fc2aa8: 4e29d400     	fadd	v0.4s, v0.4s, v9.4s
 4fc2aac: 4e24d463     	fadd	v3.4s, v3.4s, v4.4s
 4fc2ab0: eb05001f     	cmp	x0, x5
 4fc2ab4: 54ffff61     	b.ne	0x4fc2aa0 <_ZN2at6native12_GLOBAL__N_120vectorized_inner_sumIfNS1_22InnerSumCastLoadPolicyINS_3vec7DEFAULT10VectorizedIfEES7_vEENS1_14CastLoadPolicyIffEENS1_19CastStoreAccumulateIffEEEEvPrPcllll+0x380>
 4fc2ab8: aa0e03e0     	mov	x0, x14
 4fc2abc: 4e26d400     	fadd	v0.4s, v0.4s, v6.4s
 4fc2ac0: 4e23d4a3     	fadd	v3.4s, v5.4s, v3.4s
 4fc2ac4: 4e27d400     	fadd	v0.4s, v0.4s, v7.4s
 4fc2ac8: 4e28d463     	fadd	v3.4s, v3.4s, v8.4s
 4fc2acc: 4e22d400     	fadd	v0.4s, v0.4s, v2.4s
 4fc2ad0: 4e21d463     	fadd	v3.4s, v3.4s, v1.4s
 4fc2ad4: 0f000401     	movi	v1.2s, #0x0
 4fc2ad8: eb00087f     	cmp	x3, x0, lsl #2
 4fc2adc: 540000ed     	b.le	0x4fc2af8 <_ZN2at6native12_GLOBAL__N_120vectorized_inner_sumIfNS1_22InnerSumCastLoadPolicyINS_3vec7DEFAULT10VectorizedIfEES7_vEENS1_14CastLoadPolicyIffEENS1_19CastStoreAccumulateIffEEEEvPrPcllll+0x3d8>
 4fc2ae0: 8b0010e0     	add	x0, x7, x0, lsl #4
 4fc2ae4: d503201f     	nop
 4fc2ae8: bc404402     	ldr	s2, [x0], #0x4
 4fc2aec: 1e222821     	fadd	s1, s1, s2
 4fc2af0: eb00017f     	cmp	x11, x0
 4fc2af4: 54ffffa1     	b.ne	0x4fc2ae8 <_ZN2at6native12_GLOBAL__N_120vectorized_inner_sumIfNS1_22InnerSumCastLoadPolicyINS_3vec7DEFAULT10VectorizedIfEES7_vEENS1_14CastLoadPolicyIffEENS1_19CastStoreAccumulateIffEEEEvPrPcllll+0x3c8>
 4fc2af8: 5e0c0408     	mov	s8, v0.s[1]
 4fc2afc: bd400202     	ldr	s2, [x16]
 4fc2b00: 1e202821     	fadd	s1, s1, s0
 4fc2b04: 91000652     	add	x18, x18, #0x1
 4fc2b08: 5e140407     	mov	s7, v0.s[2]
 4fc2b0c: 8b0100e7     	add	x7, x7, x1
 4fc2b10: 5e1c0400     	mov	s0, v0.s[3]
 4fc2b14: 8b01014a     	add	x10, x10, x1
 4fc2b18: 5e0c0466     	mov	s6, v3.s[1]
 4fc2b1c: 8b01016b     	add	x11, x11, x1
 4fc2b20: 1e212901     	fadd	s1, s8, s1
 4fc2b24: 5e140465     	mov	s5, v3.s[2]
 4fc2b28: 5e1c0464     	mov	s4, v3.s[3]
 4fc2b2c: 1e2128e1     	fadd	s1, s7, s1
 4fc2b30: 1e212800     	fadd	s0, s0, s1
 4fc2b34: 1e232800     	fadd	s0, s0, s3
 4fc2b38: 1e2028c0     	fadd	s0, s6, s0
 4fc2b3c: 1e2028a0     	fadd	s0, s5, s0
 4fc2b40: 1e202880     	fadd	s0, s4, s0
 4fc2b44: 1e202840     	fadd	s0, s2, s0
 4fc2b48: bd000200     	str	s0, [x16]
 4fc2b4c: 8b020210     	add	x16, x16, x2
 4fc2b50: eb12009f     	cmp	x4, x18
 4fc2b54: 54ffe261     	b.ne	0x4fc27a0 <_ZN2at6native12_GLOBAL__N_120vectorized_inner_sumIfNS1_22InnerSumCastLoadPolicyINS_3vec7DEFAULT10VectorizedIfEES7_vEENS1_14CastLoadPolicyIffEENS1_19CastStoreAccumulateIffEEEEvPrPcllll+0x80>
 4fc2b58: a94153f3     	ldp	x19, x20, [sp, #0x10]
 4fc2b5c: 6d4227e8     	ldp	d8, d9, [sp, #0x20]
 4fc2b60: 6d432fea     	ldp	d10, d11, [sp, #0x30]
 4fc2b64: 6d4437ec     	ldp	d12, d13, [sp, #0x40]
 4fc2b68: 6d453fee     	ldp	d14, d15, [sp, #0x50]
 4fc2b6c: a8ca7bfd     	ldp	x29, x30, [sp], #0xa0
 4fc2b70: d65f03c0     	ret
 4fc2b74: 4f00040c     	movi	v12.4s, #0x0
 4fc2b78: 4eac1d93     	mov	v19.16b, v12.16b
 4fc2b7c: 4eac1d92     	mov	v18.16b, v12.16b
 4fc2b80: 4eac1d91     	mov	v17.16b, v12.16b
 4fc2b84: 4eac1d90     	mov	v16.16b, v12.16b
 4fc2b88: 4eac1d8f     	mov	v15.16b, v12.16b
 4fc2b8c: 4eac1d8e     	mov	v14.16b, v12.16b
 4fc2b90: 4eac1d8d     	mov	v13.16b, v12.16b
 4fc2b94: 17ffff7f     	b	0x4fc2990 <_ZN2at6native12_GLOBAL__N_120vectorized_inner_sumIfNS1_22InnerSumCastLoadPolicyINS_3vec7DEFAULT10VectorizedIfEES7_vEENS1_14CastLoadPolicyIffEENS1_19CastStoreAccumulateIffEEEEvPrPcllll+0x270>
 4fc2b98: 4f00040a     	movi	v10.4s, #0x0
 4fc2b9c: d2800000     	mov	x0, #0x0                // =0
 4fc2ba0: 4eaa1d5e     	mov	v30.16b, v10.16b
 4fc2ba4: 4eaa1d5f     	mov	v31.16b, v10.16b
 4fc2ba8: 4eaa1d49     	mov	v9.16b, v10.16b
 4fc2bac: 4eaa1d5d     	mov	v29.16b, v10.16b
 4fc2bb0: 4eaa1d5a     	mov	v26.16b, v10.16b
 4fc2bb4: 4eaa1d5c     	mov	v28.16b, v10.16b
 4fc2bb8: 4eaa1d5b     	mov	v27.16b, v10.16b
 4fc2bbc: 4eaa1d48     	mov	v8.16b, v10.16b
 4fc2bc0: 4eaa1d56     	mov	v22.16b, v10.16b
 4fc2bc4: 4eaa1d57     	mov	v23.16b, v10.16b
 4fc2bc8: 4eaa1d58     	mov	v24.16b, v10.16b
 4fc2bcc: 4eaa1d4b     	mov	v11.16b, v10.16b
 4fc2bd0: 4eaa1d55     	mov	v21.16b, v10.16b
 4fc2bd4: 4eaa1d54     	mov	v20.16b, v10.16b
 4fc2bd8: 4eaa1d59     	mov	v25.16b, v10.16b
 4fc2bdc: 4eaa1d4c     	mov	v12.16b, v10.16b
 4fc2be0: 4eaa1d53     	mov	v19.16b, v10.16b
 4fc2be4: 4eaa1d52     	mov	v18.16b, v10.16b
 4fc2be8: 4eaa1d51     	mov	v17.16b, v10.16b
 4fc2bec: 4eaa1d50     	mov	v16.16b, v10.16b
 4fc2bf0: 4eaa1d4f     	mov	v15.16b, v10.16b
 4fc2bf4: 4eaa1d4e     	mov	v14.16b, v10.16b
 4fc2bf8: 4eaa1d4d     	mov	v13.16b, v10.16b
 4fc2bfc: 17ffff6c     	b	0x4fc29ac <_ZN2at6native12_GLOBAL__N_120vectorized_inner_sumIfNS1_22InnerSumCastLoadPolicyINS_3vec7DEFAULT10VectorizedIfEES7_vEENS1_14CastLoadPolicyIffEENS1_19CastStoreAccumulateIffEEEEvPrPcllll+0x28c>
 4fc2c00: d28001ec     	mov	x12, #0xf               // =15
 4fc2c04: d2800209     	mov	x9, #0x10               // =16
 4fc2c08: 5280008d     	mov	w13, #0x4               // =4
 4fc2c0c: d2800080     	mov	x0, #0x4                // =4
 4fc2c10: 17fffef2     	b	0x4fc27d8 <_ZN2at6native12_GLOBAL__N_120vectorized_inner_sumIfNS1_22InnerSumCastLoadPolicyINS_3vec7DEFAULT10VectorizedIfEES7_vEENS1_14CastLoadPolicyIffEENS1_19CastStoreAccumulateIffEEEEvPrPcllll+0xb8>
 4fc2c14: aa1e03e0     	mov	x0, x30
 4fc2c18: 17ffffa9     	b	0x4fc2abc <_ZN2at6native12_GLOBAL__N_120vectorized_inner_sumIfNS1_22InnerSumCastLoadPolicyINS_3vec7DEFAULT10VectorizedIfEES7_vEENS1_14CastLoadPolicyIffEENS1_19CastStoreAccumulateIffEEEEvPrPcllll+0x39c>
 4fc2c1c: 4f000403     	movi	v3.4s, #0x0
 4fc2c20: 4ea31c67     	mov	v7.16b, v3.16b
 4fc2c24: 4ea31c66     	mov	v6.16b, v3.16b
 4fc2c28: 4ea31c65     	mov	v5.16b, v3.16b
 4fc2c2c: 4ea31c62     	mov	v2.16b, v3.16b
 4fc2c30: 4ea31c64     	mov	v4.16b, v3.16b
 4fc2c34: 4ea31c61     	mov	v1.16b, v3.16b
 4fc2c38: 4ea31c60     	mov	v0.16b, v3.16b
 4fc2c3c: 17ffff7c     	b	0x4fc2a2c <_ZN2at6native12_GLOBAL__N_120vectorized_inner_sumIfNS1_22InnerSumCastLoadPolicyINS_3vec7DEFAULT10VectorizedIfEES7_vEENS1_14CastLoadPolicyIffEENS1_19CastStoreAccumulateIffEEEEvPrPcllll+0x30c>
 4fc2c40: 4f00040b     	movi	v11.4s, #0x0
 4fc2c44: d2800000     	mov	x0, #0x0                // =0
 4fc2c48: 4eab1d79     	mov	v25.16b, v11.16b
 4fc2c4c: 4eab1d6c     	mov	v12.16b, v11.16b
 4fc2c50: 4eab1d7c     	mov	v28.16b, v11.16b
 4fc2c54: 4eab1d73     	mov	v19.16b, v11.16b
 4fc2c58: 4eab1d72     	mov	v18.16b, v11.16b
 4fc2c5c: 4eab1d71     	mov	v17.16b, v11.16b
 4fc2c60: 4eab1d70     	mov	v16.16b, v11.16b
 4fc2c64: 4eab1d6f     	mov	v15.16b, v11.16b
 4fc2c68: 4eab1d6e     	mov	v14.16b, v11.16b
 4fc2c6c: 4eab1d78     	mov	v24.16b, v11.16b
 4fc2c70: 4eab1d6d     	mov	v13.16b, v11.16b
 4fc2c74: 4eab1d7b     	mov	v27.16b, v11.16b
 4fc2c78: 4eab1d7a     	mov	v26.16b, v11.16b
 4fc2c7c: 4eab1d77     	mov	v23.16b, v11.16b
 4fc2c80: 4eab1d7d     	mov	v29.16b, v11.16b
 4fc2c84: 4eab1d76     	mov	v22.16b, v11.16b
 4fc2c88: 4eab1d6a     	mov	v10.16b, v11.16b
 4fc2c8c: 4eab1d7e     	mov	v30.16b, v11.16b
 4fc2c90: 4eab1d7f     	mov	v31.16b, v11.16b
 4fc2c94: 4eab1d69     	mov	v9.16b, v11.16b
 4fc2c98: 4eab1d68     	mov	v8.16b, v11.16b
 4fc2c9c: 4eab1d75     	mov	v21.16b, v11.16b
 4fc2ca0: 4eab1d74     	mov	v20.16b, v11.16b
 4fc2ca4: 17ffff44     	b	0x4fc29b4 <_ZN2at6native12_GLOBAL__N_120vectorized_inner_sumIfNS1_22InnerSumCastLoadPolicyINS_3vec7DEFAULT10VectorizedIfEES7_vEENS1_14CastLoadPolicyIffEENS1_19CastStoreAccumulateIffEEEEvPrPcllll+0x294>
