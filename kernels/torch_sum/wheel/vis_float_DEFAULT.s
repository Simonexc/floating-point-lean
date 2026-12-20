0000000004fc2720 <_ZN2at6native12_GLOBAL__N_120vectorized_inner_sumIfNS1_22InnerSumCastLoadPolicyINS_3vec7DEFAULT10VectorizedIfEES7_vEENS1_14CastLoadPolicyIffEENS1_19CastStoreAccumulateIffEEEEvPrPcllll>:
 4fc2720:      	cmp	x4, #0x0
 4fc2724:      	b.gt	0x4fc272c <_ZN2at6native12_GLOBAL__N_120vectorized_inner_sumIfNS1_22InnerSumCastLoadPolicyINS_3vec7DEFAULT10VectorizedIfEES7_vEENS1_14CastLoadPolicyIffEENS1_19CastStoreAccumulateIffEEEEvPrPcllll+0xc>
 4fc2728:      	ret
 4fc272c:      	cmp	x3, #0x0
 4fc2730:      	add	x8, x3, #0x1f
 4fc2734:      	csel	x8, x8, x3, lt
 4fc2738:      	add	x17, x3, #0x3
 4fc273c:      	csel	x17, x17, x3, lt
 4fc2740:      	stp	x29, x30, [sp, #-0xa0]!
 4fc2744:      	asr	x8, x8, #5
 4fc2748:      	asr	x17, x17, #2
 4fc274c:      	mov	x29, sp
 4fc2750:      	lsl	x30, x8, #3
 4fc2754:      	sub	x5, x17, #0x2
 4fc2758:      	ldp	x16, x7, [x0]
 4fc275c:      	sub	x5, x5, x30
 4fc2760:      	add	x6, x30, #0x2
 4fc2764:      	stp	x19, x20, [sp, #0x10]
 4fc2768:      	lsr	x15, x5, #1
 4fc276c:      	add	x15, x15, x8, lsl #2
 4fc2770:      	and	x5, x5, #0xfffffffffffffffe
 4fc2774:      	add	x15, x15, #0x1
 4fc2778:      	add	x14, x5, x6
 4fc277c:      	add	x19, x30, #0x1
 4fc2780:      	add	x10, x7, x8, lsl #7
 4fc2784:      	lsl	x15, x15, #5
 4fc2788:      	add	x11, x7, x3, lsl #2
 4fc278c:      	mov	x18, #0x0               // =0
 4fc2790:      	stp	d8, d9, [sp, #0x20]
 4fc2794:      	stp	d10, d11, [sp, #0x30]
 4fc2798:      	stp	d12, d13, [sp, #0x40]
 4fc279c:      	stp	d14, d15, [sp, #0x50]
 4fc27a0:      	cmp	x3, #0x5f
 4fc27a4:      	b.le	0x4fc2b98 <_ZN2at6native12_GLOBAL__N_120vectorized_inner_sumIfNS1_22InnerSumCastLoadPolicyINS_3vec7DEFAULT10VectorizedIfEES7_vEENS1_14CastLoadPolicyIffEENS1_19CastStoreAccumulateIffEEEEvPrPcllll+0x478>
 4fc27a8:      	sub	x5, x8, #0x1
 4fc27ac:      	mov	w0, #0x40               // =64
 4fc27b0:      	clz	x5, x5
 4fc27b4:      	sub	w0, w0, w5
 4fc27b8:      	cmp	w0, #0x13
 4fc27bc:      	b.le	0x4fc2c00 <_ZN2at6native12_GLOBAL__N_120vectorized_inner_sumIfNS1_22InnerSumCastLoadPolicyINS_3vec7DEFAULT10VectorizedIfEES7_vEENS1_14CastLoadPolicyIffEENS1_19CastStoreAccumulateIffEEEEvPrPcllll+0x4e0>
 4fc27c0:      	sbfx	x0, x0, #2, #30
 4fc27c4:      	mov	w9, #0x1                // =1
 4fc27c8:      	mov	w13, w0
 4fc27cc:      	lsl	w9, w9, w0
 4fc27d0:      	sxtw	x9, w9
 4fc27d4:      	sub	x12, x9, #0x1
 4fc27d8:      	cmp	x8, x9
 4fc27dc:      	b.lt	0x4fc2c40 <_ZN2at6native12_GLOBAL__N_120vectorized_inner_sumIfNS1_22InnerSumCastLoadPolicyINS_3vec7DEFAULT10VectorizedIfEES7_vEENS1_14CastLoadPolicyIffEENS1_19CastStoreAccumulateIffEEEEvPrPcllll+0x520>
 4fc27e0:      	movi	v10.4s, #0x0
 4fc27e4:      	lsl	x0, x0, #1
 4fc27e8:      	lsl	x20, x9, #7
 4fc27ec:      	mov	x6, x9
 4fc27f0:      	add	x5, x7, x20
 4fc27f4:      	lsl	x13, x12, x13
 4fc27f8:      	lsl	x12, x12, x0
 4fc27fc:      	mov	x0, #0x0                // =0
 4fc2800:      	mov	v30.16b, v10.16b
 4fc2804:      	mov	v31.16b, v10.16b
 4fc2808:      	mov	v9.16b, v10.16b
 4fc280c:      	mov	v29.16b, v10.16b
 4fc2810:      	mov	v26.16b, v10.16b
 4fc2814:      	mov	v28.16b, v10.16b
 4fc2818:      	mov	v27.16b, v10.16b
 4fc281c:      	mov	v8.16b, v10.16b
 4fc2820:      	mov	v22.16b, v10.16b
 4fc2824:      	mov	v23.16b, v10.16b
 4fc2828:      	mov	v24.16b, v10.16b
 4fc282c:      	mov	v11.16b, v10.16b
 4fc2830:      	mov	v21.16b, v10.16b
 4fc2834:      	mov	v20.16b, v10.16b
 4fc2838:      	mov	v25.16b, v10.16b
 4fc283c:      	mov	v12.16b, v10.16b
 4fc2840:      	mov	v19.16b, v10.16b
 4fc2844:      	mov	v18.16b, v10.16b
 4fc2848:      	mov	v17.16b, v10.16b
 4fc284c:      	mov	v16.16b, v10.16b
 4fc2850:      	mov	v15.16b, v10.16b
 4fc2854:      	mov	v14.16b, v10.16b
 4fc2858:      	mov	v13.16b, v10.16b
 4fc285c:      	nop
 4fc2860:      	movi	v0.4s, #0x0
 4fc2864:      	add	x0, x7, x0, lsl #7
 4fc2868:      	stp	q11, q22, [sp, #0x60]
 4fc286c:      	stp	q21, q10, [sp, #0x80]
 4fc2870:      	mov	v7.16b, v0.16b
 4fc2874:      	mov	v6.16b, v0.16b
 4fc2878:      	mov	v5.16b, v0.16b
 4fc287c:      	mov	v4.16b, v0.16b
 4fc2880:      	mov	v3.16b, v0.16b
 4fc2884:      	mov	v2.16b, v0.16b
 4fc2888:      	mov	v1.16b, v0.16b
 4fc288c:      	nop
 4fc2890:      	ldp	q10, q11, [x0]
 4fc2894:      	ldp	q22, q21, [x0, #0x40]
 4fc2898:      	add	x0, x0, #0x80
 4fc289c:      	fadd	v1.4s, v1.4s, v10.4s
 4fc28a0:      	ldur	q10, [x0, #-0x60]
 4fc28a4:      	fadd	v2.4s, v2.4s, v11.4s
 4fc28a8:      	ldur	q11, [x0, #-0x20]
 4fc28ac:      	fadd	v3.4s, v3.4s, v10.4s
 4fc28b0:      	ldur	q10, [x0, #-0x50]
 4fc28b4:      	fadd	v5.4s, v5.4s, v22.4s
 4fc28b8:      	fadd	v6.4s, v6.4s, v21.4s
 4fc28bc:      	fadd	v4.4s, v4.4s, v10.4s
 4fc28c0:      	ldur	q10, [x0, #-0x10]
 4fc28c4:      	fadd	v7.4s, v7.4s, v11.4s
 4fc28c8:      	fadd	v0.4s, v0.4s, v10.4s
 4fc28cc:      	cmp	x0, x5
 4fc28d0:      	b.ne	0x4fc2890 <_ZN2at6native12_GLOBAL__N_120vectorized_inner_sumIfNS1_22InnerSumCastLoadPolicyINS_3vec7DEFAULT10VectorizedIfEES7_vEENS1_14CastLoadPolicyIffEENS1_19CastStoreAccumulateIffEEEEvPrPcllll+0x170>
 4fc28d4:      	ldp	q11, q22, [sp, #0x60]
 4fc28d8:      	mov	x0, x6
 4fc28dc:      	ldp	q21, q10, [sp, #0x80]
 4fc28e0:      	fadd	v13.4s, v13.4s, v1.4s
 4fc28e4:      	fadd	v14.4s, v14.4s, v2.4s
 4fc28e8:      	fadd	v15.4s, v15.4s, v3.4s
 4fc28ec:      	fadd	v16.4s, v16.4s, v4.4s
 4fc28f0:      	fadd	v17.4s, v17.4s, v5.4s
 4fc28f4:      	fadd	v18.4s, v18.4s, v6.4s
 4fc28f8:      	fadd	v19.4s, v19.4s, v7.4s
 4fc28fc:      	fadd	v12.4s, v12.4s, v0.4s
 4fc2900:      	tst	x13, x6
 4fc2904:      	b.ne	0x4fc2990 <_ZN2at6native12_GLOBAL__N_120vectorized_inner_sumIfNS1_22InnerSumCastLoadPolicyINS_3vec7DEFAULT10VectorizedIfEES7_vEENS1_14CastLoadPolicyIffEENS1_19CastStoreAccumulateIffEEEEvPrPcllll+0x270>
 4fc2908:      	fadd	v25.4s, v25.4s, v13.4s
 4fc290c:      	fadd	v20.4s, v20.4s, v14.4s
 4fc2910:      	fadd	v21.4s, v21.4s, v15.4s
 4fc2914:      	fadd	v11.4s, v11.4s, v16.4s
 4fc2918:      	fadd	v24.4s, v24.4s, v17.4s
 4fc291c:      	fadd	v23.4s, v23.4s, v18.4s
 4fc2920:      	fadd	v22.4s, v22.4s, v19.4s
 4fc2924:      	fadd	v8.4s, v8.4s, v12.4s
 4fc2928:      	tst	x12, x6
 4fc292c:      	b.ne	0x4fc2b74 <_ZN2at6native12_GLOBAL__N_120vectorized_inner_sumIfNS1_22InnerSumCastLoadPolicyINS_3vec7DEFAULT10VectorizedIfEES7_vEENS1_14CastLoadPolicyIffEENS1_19CastStoreAccumulateIffEEEEvPrPcllll+0x454>
 4fc2930:      	fadd	v28.4s, v28.4s, v8.4s
 4fc2934:      	movi	v8.4s, #0x0
 4fc2938:      	fadd	v27.4s, v27.4s, v25.4s
 4fc293c:      	fadd	v10.4s, v10.4s, v20.4s
 4fc2940:      	fadd	v26.4s, v26.4s, v21.4s
 4fc2944:      	fadd	v29.4s, v29.4s, v11.4s
 4fc2948:      	fadd	v9.4s, v9.4s, v24.4s
 4fc294c:      	fadd	v31.4s, v31.4s, v23.4s
 4fc2950:      	fadd	v30.4s, v30.4s, v22.4s
 4fc2954:      	mov	v23.16b, v8.16b
 4fc2958:      	mov	v22.16b, v8.16b
 4fc295c:      	mov	v24.16b, v8.16b
 4fc2960:      	mov	v11.16b, v8.16b
 4fc2964:      	mov	v21.16b, v8.16b
 4fc2968:      	mov	v20.16b, v8.16b
 4fc296c:      	mov	v25.16b, v8.16b
 4fc2970:      	mov	v12.16b, v8.16b
 4fc2974:      	mov	v19.16b, v8.16b
 4fc2978:      	mov	v18.16b, v8.16b
 4fc297c:      	mov	v17.16b, v8.16b
 4fc2980:      	mov	v16.16b, v8.16b
 4fc2984:      	mov	v15.16b, v8.16b
 4fc2988:      	mov	v14.16b, v8.16b
 4fc298c:      	mov	v13.16b, v8.16b
 4fc2990:      	add	x6, x9, x6
 4fc2994:      	add	x5, x5, x20
 4fc2998:      	cmp	x8, x6
 4fc299c:      	b.ge	0x4fc2860 <_ZN2at6native12_GLOBAL__N_120vectorized_inner_sumIfNS1_22InnerSumCastLoadPolicyINS_3vec7DEFAULT10VectorizedIfEES7_vEENS1_14CastLoadPolicyIffEENS1_19CastStoreAccumulateIffEEEEvPrPcllll+0x140>
 4fc29a0:      	mov	v0.16b, v28.16b
 4fc29a4:      	mov	v28.16b, v10.16b
 4fc29a8:      	mov	v10.16b, v0.16b
 4fc29ac:      	cmp	x8, x0
 4fc29b0:      	b.le	0x4fc2c1c <_ZN2at6native12_GLOBAL__N_120vectorized_inner_sumIfNS1_22InnerSumCastLoadPolicyINS_3vec7DEFAULT10VectorizedIfEES7_vEENS1_14CastLoadPolicyIffEENS1_19CastStoreAccumulateIffEEEEvPrPcllll+0x4fc>
 4fc29b4:      	movi	v3.4s, #0x0
 4fc29b8:      	add	x0, x7, x0, lsl #7
 4fc29bc:      	stp	q11, q22, [sp, #0x60]
 4fc29c0:      	stp	q21, q28, [sp, #0x80]
 4fc29c4:      	mov	v7.16b, v3.16b
 4fc29c8:      	mov	v6.16b, v3.16b
 4fc29cc:      	mov	v5.16b, v3.16b
 4fc29d0:      	mov	v2.16b, v3.16b
 4fc29d4:      	mov	v4.16b, v3.16b
 4fc29d8:      	mov	v1.16b, v3.16b
 4fc29dc:      	mov	v0.16b, v3.16b
 4fc29e0:      	ldp	q11, q21, [x0]
 4fc29e4:      	ldp	q28, q22, [x0, #0x40]
 4fc29e8:      	add	x0, x0, #0x80
 4fc29ec:      	fadd	v0.4s, v0.4s, v11.4s
 4fc29f0:      	ldur	q11, [x0, #-0x60]
 4fc29f4:      	fadd	v1.4s, v1.4s, v21.4s
 4fc29f8:      	ldur	q21, [x0, #-0x20]
 4fc29fc:      	fadd	v4.4s, v4.4s, v11.4s
 4fc2a00:      	ldur	q11, [x0, #-0x50]
 4fc2a04:      	fadd	v5.4s, v5.4s, v28.4s
 4fc2a08:      	fadd	v6.4s, v6.4s, v22.4s
 4fc2a0c:      	fadd	v2.4s, v2.4s, v11.4s
 4fc2a10:      	ldur	q11, [x0, #-0x10]
 4fc2a14:      	fadd	v7.4s, v7.4s, v21.4s
 4fc2a18:      	fadd	v3.4s, v3.4s, v11.4s
 4fc2a1c:      	cmp	x10, x0
 4fc2a20:      	b.ne	0x4fc29e0 <_ZN2at6native12_GLOBAL__N_120vectorized_inner_sumIfNS1_22InnerSumCastLoadPolicyINS_3vec7DEFAULT10VectorizedIfEES7_vEENS1_14CastLoadPolicyIffEENS1_19CastStoreAccumulateIffEEEEvPrPcllll+0x2c0>
 4fc2a24:      	ldp	q11, q22, [sp, #0x60]
 4fc2a28:      	ldp	q21, q28, [sp, #0x80]
 4fc2a2c:      	add	x5, x15, x7
 4fc2a30:      	fadd	v0.4s, v0.4s, v13.4s
 4fc2a34:      	mov	x0, x10
 4fc2a38:      	fadd	v13.4s, v1.4s, v14.4s
 4fc2a3c:      	fadd	v4.4s, v4.4s, v15.4s
 4fc2a40:      	fadd	v14.4s, v2.4s, v16.4s
 4fc2a44:      	fadd	v15.4s, v5.4s, v17.4s
 4fc2a48:      	fadd	v6.4s, v6.4s, v18.4s
 4fc2a4c:      	fadd	v2.4s, v7.4s, v19.4s
 4fc2a50:      	fadd	v1.4s, v3.4s, v12.4s
 4fc2a54:      	fadd	v5.4s, v14.4s, v11.4s
 4fc2a58:      	fadd	v0.4s, v0.4s, v25.4s
 4fc2a5c:      	fadd	v11.4s, v6.4s, v23.4s
 4fc2a60:      	fadd	v1.4s, v1.4s, v8.4s
 4fc2a64:      	fadd	v3.4s, v13.4s, v20.4s
 4fc2a68:      	fadd	v4.4s, v4.4s, v21.4s
 4fc2a6c:      	fadd	v7.4s, v15.4s, v24.4s
 4fc2a70:      	fadd	v2.4s, v2.4s, v22.4s
 4fc2a74:      	fadd	v0.4s, v0.4s, v27.4s
 4fc2a78:      	fadd	v3.4s, v3.4s, v28.4s
 4fc2a7c:      	fadd	v6.4s, v4.4s, v26.4s
 4fc2a80:      	fadd	v5.4s, v5.4s, v29.4s
 4fc2a84:      	fadd	v7.4s, v7.4s, v9.4s
 4fc2a88:      	fadd	v8.4s, v11.4s, v31.4s
 4fc2a8c:      	fadd	v2.4s, v2.4s, v30.4s
 4fc2a90:      	fadd	v1.4s, v1.4s, v10.4s
 4fc2a94:      	cmp	x17, x19
 4fc2a98:      	b.le	0x4fc2c14 <_ZN2at6native12_GLOBAL__N_120vectorized_inner_sumIfNS1_22InnerSumCastLoadPolicyINS_3vec7DEFAULT10VectorizedIfEES7_vEENS1_14CastLoadPolicyIffEENS1_19CastStoreAccumulateIffEEEEvPrPcllll+0x4f4>
 4fc2a9c:      	nop
 4fc2aa0:      	ldp	q9, q4, [x0]
 4fc2aa4:      	add	x0, x0, #0x20
 4fc2aa8:      	fadd	v0.4s, v0.4s, v9.4s
 4fc2aac:      	fadd	v3.4s, v3.4s, v4.4s
 4fc2ab0:      	cmp	x0, x5
 4fc2ab4:      	b.ne	0x4fc2aa0 <_ZN2at6native12_GLOBAL__N_120vectorized_inner_sumIfNS1_22InnerSumCastLoadPolicyINS_3vec7DEFAULT10VectorizedIfEES7_vEENS1_14CastLoadPolicyIffEENS1_19CastStoreAccumulateIffEEEEvPrPcllll+0x380>
 4fc2ab8:      	mov	x0, x14
 4fc2abc:      	fadd	v0.4s, v0.4s, v6.4s
 4fc2ac0:      	fadd	v3.4s, v5.4s, v3.4s
 4fc2ac4:      	fadd	v0.4s, v0.4s, v7.4s
 4fc2ac8:      	fadd	v3.4s, v3.4s, v8.4s
 4fc2acc:      	fadd	v0.4s, v0.4s, v2.4s
 4fc2ad0:      	fadd	v3.4s, v3.4s, v1.4s
 4fc2ad4:      	movi	v1.2s, #0x0
 4fc2ad8:      	cmp	x3, x0, lsl #2
 4fc2adc:      	b.le	0x4fc2af8 <_ZN2at6native12_GLOBAL__N_120vectorized_inner_sumIfNS1_22InnerSumCastLoadPolicyINS_3vec7DEFAULT10VectorizedIfEES7_vEENS1_14CastLoadPolicyIffEENS1_19CastStoreAccumulateIffEEEEvPrPcllll+0x3d8>
 4fc2ae0:      	add	x0, x7, x0, lsl #4
 4fc2ae4:      	nop
 4fc2ae8:      	ldr	s2, [x0], #0x4
 4fc2aec:      	fadd	s1, s1, s2
 4fc2af0:      	cmp	x11, x0
 4fc2af4:      	b.ne	0x4fc2ae8 <_ZN2at6native12_GLOBAL__N_120vectorized_inner_sumIfNS1_22InnerSumCastLoadPolicyINS_3vec7DEFAULT10VectorizedIfEES7_vEENS1_14CastLoadPolicyIffEENS1_19CastStoreAccumulateIffEEEEvPrPcllll+0x3c8>
 4fc2af8:      	mov	s8, v0.s[1]
 4fc2afc:      	ldr	s2, [x16]
 4fc2b00:      	fadd	s1, s1, s0
 4fc2b04:      	add	x18, x18, #0x1
 4fc2b08:      	mov	s7, v0.s[2]
 4fc2b0c:      	add	x7, x7, x1
 4fc2b10:      	mov	s0, v0.s[3]
 4fc2b14:      	add	x10, x10, x1
 4fc2b18:      	mov	s6, v3.s[1]
 4fc2b1c:      	add	x11, x11, x1
 4fc2b20:      	fadd	s1, s8, s1
 4fc2b24:      	mov	s5, v3.s[2]
 4fc2b28:      	mov	s4, v3.s[3]
 4fc2b2c:      	fadd	s1, s7, s1
 4fc2b30:      	fadd	s0, s0, s1
 4fc2b34:      	fadd	s0, s0, s3
 4fc2b38:      	fadd	s0, s6, s0
 4fc2b3c:      	fadd	s0, s5, s0
 4fc2b40:      	fadd	s0, s4, s0
 4fc2b44:      	fadd	s0, s2, s0
 4fc2b48:      	str	s0, [x16]
 4fc2b4c:      	add	x16, x16, x2
 4fc2b50:      	cmp	x4, x18
 4fc2b54:      	b.ne	0x4fc27a0 <_ZN2at6native12_GLOBAL__N_120vectorized_inner_sumIfNS1_22InnerSumCastLoadPolicyINS_3vec7DEFAULT10VectorizedIfEES7_vEENS1_14CastLoadPolicyIffEENS1_19CastStoreAccumulateIffEEEEvPrPcllll+0x80>
 4fc2b58:      	ldp	x19, x20, [sp, #0x10]
 4fc2b5c:      	ldp	d8, d9, [sp, #0x20]
 4fc2b60:      	ldp	d10, d11, [sp, #0x30]
 4fc2b64:      	ldp	d12, d13, [sp, #0x40]
 4fc2b68:      	ldp	d14, d15, [sp, #0x50]
 4fc2b6c:      	ldp	x29, x30, [sp], #0xa0
 4fc2b70:      	ret
 4fc2b74:      	movi	v12.4s, #0x0
 4fc2b78:      	mov	v19.16b, v12.16b
 4fc2b7c:      	mov	v18.16b, v12.16b
 4fc2b80:      	mov	v17.16b, v12.16b
 4fc2b84:      	mov	v16.16b, v12.16b
 4fc2b88:      	mov	v15.16b, v12.16b
 4fc2b8c:      	mov	v14.16b, v12.16b
 4fc2b90:      	mov	v13.16b, v12.16b
 4fc2b94:      	b	0x4fc2990 <_ZN2at6native12_GLOBAL__N_120vectorized_inner_sumIfNS1_22InnerSumCastLoadPolicyINS_3vec7DEFAULT10VectorizedIfEES7_vEENS1_14CastLoadPolicyIffEENS1_19CastStoreAccumulateIffEEEEvPrPcllll+0x270>
 4fc2b98:      	movi	v10.4s, #0x0
 4fc2b9c:      	mov	x0, #0x0                // =0
 4fc2ba0:      	mov	v30.16b, v10.16b
 4fc2ba4:      	mov	v31.16b, v10.16b
 4fc2ba8:      	mov	v9.16b, v10.16b
 4fc2bac:      	mov	v29.16b, v10.16b
 4fc2bb0:      	mov	v26.16b, v10.16b
 4fc2bb4:      	mov	v28.16b, v10.16b
 4fc2bb8:      	mov	v27.16b, v10.16b
 4fc2bbc:      	mov	v8.16b, v10.16b
 4fc2bc0:      	mov	v22.16b, v10.16b
 4fc2bc4:      	mov	v23.16b, v10.16b
 4fc2bc8:      	mov	v24.16b, v10.16b
 4fc2bcc:      	mov	v11.16b, v10.16b
 4fc2bd0:      	mov	v21.16b, v10.16b
 4fc2bd4:      	mov	v20.16b, v10.16b
 4fc2bd8:      	mov	v25.16b, v10.16b
 4fc2bdc:      	mov	v12.16b, v10.16b
 4fc2be0:      	mov	v19.16b, v10.16b
 4fc2be4:      	mov	v18.16b, v10.16b
 4fc2be8:      	mov	v17.16b, v10.16b
 4fc2bec:      	mov	v16.16b, v10.16b
 4fc2bf0:      	mov	v15.16b, v10.16b
 4fc2bf4:      	mov	v14.16b, v10.16b
 4fc2bf8:      	mov	v13.16b, v10.16b
 4fc2bfc:      	b	0x4fc29ac <_ZN2at6native12_GLOBAL__N_120vectorized_inner_sumIfNS1_22InnerSumCastLoadPolicyINS_3vec7DEFAULT10VectorizedIfEES7_vEENS1_14CastLoadPolicyIffEENS1_19CastStoreAccumulateIffEEEEvPrPcllll+0x28c>
 4fc2c00:      	mov	x12, #0xf               // =15
 4fc2c04:      	mov	x9, #0x10               // =16
 4fc2c08:      	mov	w13, #0x4               // =4
 4fc2c0c:      	mov	x0, #0x4                // =4
 4fc2c10:      	b	0x4fc27d8 <_ZN2at6native12_GLOBAL__N_120vectorized_inner_sumIfNS1_22InnerSumCastLoadPolicyINS_3vec7DEFAULT10VectorizedIfEES7_vEENS1_14CastLoadPolicyIffEENS1_19CastStoreAccumulateIffEEEEvPrPcllll+0xb8>
 4fc2c14:      	mov	x0, x30
 4fc2c18:      	b	0x4fc2abc <_ZN2at6native12_GLOBAL__N_120vectorized_inner_sumIfNS1_22InnerSumCastLoadPolicyINS_3vec7DEFAULT10VectorizedIfEES7_vEENS1_14CastLoadPolicyIffEENS1_19CastStoreAccumulateIffEEEEvPrPcllll+0x39c>
 4fc2c1c:      	movi	v3.4s, #0x0
 4fc2c20:      	mov	v7.16b, v3.16b
 4fc2c24:      	mov	v6.16b, v3.16b
 4fc2c28:      	mov	v5.16b, v3.16b
 4fc2c2c:      	mov	v2.16b, v3.16b
 4fc2c30:      	mov	v4.16b, v3.16b
 4fc2c34:      	mov	v1.16b, v3.16b
 4fc2c38:      	mov	v0.16b, v3.16b
 4fc2c3c:      	b	0x4fc2a2c <_ZN2at6native12_GLOBAL__N_120vectorized_inner_sumIfNS1_22InnerSumCastLoadPolicyINS_3vec7DEFAULT10VectorizedIfEES7_vEENS1_14CastLoadPolicyIffEENS1_19CastStoreAccumulateIffEEEEvPrPcllll+0x30c>
 4fc2c40:      	movi	v11.4s, #0x0
 4fc2c44:      	mov	x0, #0x0                // =0
 4fc2c48:      	mov	v25.16b, v11.16b
 4fc2c4c:      	mov	v12.16b, v11.16b
 4fc2c50:      	mov	v28.16b, v11.16b
 4fc2c54:      	mov	v19.16b, v11.16b
 4fc2c58:      	mov	v18.16b, v11.16b
 4fc2c5c:      	mov	v17.16b, v11.16b
 4fc2c60:      	mov	v16.16b, v11.16b
 4fc2c64:      	mov	v15.16b, v11.16b
 4fc2c68:      	mov	v14.16b, v11.16b
 4fc2c6c:      	mov	v24.16b, v11.16b
 4fc2c70:      	mov	v13.16b, v11.16b
 4fc2c74:      	mov	v27.16b, v11.16b
 4fc2c78:      	mov	v26.16b, v11.16b
 4fc2c7c:      	mov	v23.16b, v11.16b
 4fc2c80:      	mov	v29.16b, v11.16b
 4fc2c84:      	mov	v22.16b, v11.16b
 4fc2c88:      	mov	v10.16b, v11.16b
 4fc2c8c:      	mov	v30.16b, v11.16b
 4fc2c90:      	mov	v31.16b, v11.16b
 4fc2c94:      	mov	v9.16b, v11.16b
 4fc2c98:      	mov	v8.16b, v11.16b
 4fc2c9c:      	mov	v21.16b, v11.16b
 4fc2ca0:      	mov	v20.16b, v11.16b
 4fc2ca4:      	b	0x4fc29b4 <_ZN2at6native12_GLOBAL__N_120vectorized_inner_sumIfNS1_22InnerSumCastLoadPolicyINS_3vec7DEFAULT10VectorizedIfEES7_vEENS1_14CastLoadPolicyIffEENS1_19CastStoreAccumulateIffEEEEvPrPcllll+0x294>
