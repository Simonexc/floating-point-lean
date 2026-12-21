00000000033dc3b0 <_ZN2at6native12_GLOBAL__N_120vectorized_inner_sumIfNS1_22InnerSumCastLoadPolicyINS_3vec6SVE12810VectorizedIfEES7_vEENS1_14CastLoadPolicyIffEENS1_19CastStoreAccumulateIffEEEEvPrPcllll>:
 33dc3b0: f100009f     	cmp	x4, #0x0
 33dc3b4: 5400004c     	b.gt	0x33dc3bc <_ZN2at6native12_GLOBAL__N_120vectorized_inner_sumIfNS1_22InnerSumCastLoadPolicyINS_3vec6SVE12810VectorizedIfEES7_vEENS1_14CastLoadPolicyIffEENS1_19CastStoreAccumulateIffEEEEvPrPcllll+0xc>
 33dc3b8: d65f03c0     	svc	#0x0
 33dc3bc: f100007f     	cmp	x3, #0x0
 33dc3c0: 91007c67     	add	x7, x3, #0x1f
 33dc3c4: 9a83b0e7     	csel	x7, x7, x3, lt
 33dc3c8: 91000c6f     	add	x15, x3, #0x3
 33dc3cc: 9a83b1ef     	csel	x15, x15, x3, lt
 33dc3d0: a9b57bfd     	stp	x29, x30, [sp, #-0xb0]!
 33dc3d4: 9345fce7     	asr	x7, x7, #5
 33dc3d8: 9342fdef     	asr	x15, x15, #2
 33dc3dc: 910003fd     	mov	x29, sp
 33dc3e0: d37df0f2     	lsl	x18, x7, #3
 33dc3e4: d10009e5     	sub	x5, x15, #0x2
 33dc3e8: a940440e     	ldp	x14, x17, [x0]
 33dc3ec: cb1200a5     	sub	x5, x5, x18
 33dc3f0: d379e0e8     	lsl	x8, x7, #7
 33dc3f4: 91000a46     	add	x6, x18, #0x2
 33dc3f8: d341fcad     	lsr	x13, x5, #1
 33dc3fc: cb0803fe     	neg	x30, x8
 33dc400: 8b0709ad     	add	x13, x13, x7, lsl #2
 33dc404: 927ff8a5     	and	x5, x5, #0xfffffffffffffffe
 33dc408: 910005ad     	add	x13, x13, #0x1
 33dc40c: 8b0600ac     	add	x12, x5, x6
 33dc410: cb1103de     	sub	x30, x30, x17
 33dc414: 8b080228     	add	x8, x17, x8
 33dc418: d37be9ad     	lsl	x13, x13, #5
 33dc41c: aa1103e9     	mov	x9, x17
 33dc420: a90153f3     	stp	x19, x20, [sp, #0x10]
 33dc424: 91000653     	add	x19, x18, #0x1
 33dc428: d2800010     	mov	x16, #0x0               // =0
 33dc42c: 6d0327e8     	stp	d8, d9, [sp, #0x30]
 33dc430: 6d042fea     	stp	d10, d11, [sp, #0x40]
 33dc434: 6d0537ec     	stp	d12, d13, [sp, #0x50]
 33dc438: 6d063fee     	stp	d14, d15, [sp, #0x60]
 33dc43c: f1017c7f     	cmp	x3, #0x5f
 33dc440: 540020cd     	b.le	0x33dc858 <_ZN2at6native12_GLOBAL__N_120vectorized_inner_sumIfNS1_22InnerSumCastLoadPolicyINS_3vec6SVE12810VectorizedIfEES7_vEENS1_14CastLoadPolicyIffEENS1_19CastStoreAccumulateIffEEEEvPrPcllll+0x4a8>
 33dc444: d10004e5     	sub	x5, x7, #0x1
 33dc448: 52800800     	mov	w0, #0x40               // =64
 33dc44c: dac010a5     	clz	x5, x5
 33dc450: f90013f5     	str	x21, [sp, #0x20]
 33dc454: 4b050000     	sub	w0, w0, w5
 33dc458: 71004c1f     	cmp	w0, #0x13
 33dc45c: 5400232d     	b.le	0x33dc8c0 <_ZN2at6native12_GLOBAL__N_120vectorized_inner_sumIfNS1_22InnerSumCastLoadPolicyINS_3vec6SVE12810VectorizedIfEES7_vEENS1_14CastLoadPolicyIffEENS1_19CastStoreAccumulateIffEEEEvPrPcllll+0x510>
 33dc460: 93427c00     	sbfx	x0, x0, #2, #30
 33dc464: 5280002a     	mov	w10, #0x1               // =1
 33dc468: 2a0003f4     	mov	w20, w0
 33dc46c: 1ac0214a     	lsl	w10, w10, w0
 33dc470: 93407d4a     	sxtw	x10, w10
 33dc474: d100054b     	sub	x11, x10, #0x1
 33dc478: eb0a00ff     	cmp	x7, x10
 33dc47c: 5400246b     	b.lt	0x33dc908 <_ZN2at6native12_GLOBAL__N_120vectorized_inner_sumIfNS1_22InnerSumCastLoadPolicyINS_3vec6SVE12810VectorizedIfEES7_vEENS1_14CastLoadPolicyIffEENS1_19CastStoreAccumulateIffEEEEvPrPcllll+0x558>
 33dc480: 4f00040a     	movi	v10.4s, #0x0
 33dc484: d37ff800     	lsl	x0, x0, #1
 33dc488: d379e155     	lsl	x21, x10, #7
 33dc48c: aa0a03e6     	mov	x6, x10
 33dc490: 8b0902a5     	add	x5, x21, x9
 33dc494: 9ad42174     	lsl	x20, x11, x20
 33dc498: 9ac0216b     	lsl	x11, x11, x0
 33dc49c: d2800000     	mov	x0, #0x0                // =0
 33dc4a0: 4eaa1d5e     	mov	v30.16b, v10.16b
 33dc4a4: 4eaa1d5f     	mov	v31.16b, v10.16b
 33dc4a8: 4eaa1d49     	mov	v9.16b, v10.16b
 33dc4ac: 4eaa1d5d     	mov	v29.16b, v10.16b
 33dc4b0: 4eaa1d5a     	mov	v26.16b, v10.16b
 33dc4b4: 4eaa1d5c     	mov	v28.16b, v10.16b
 33dc4b8: 4eaa1d5b     	mov	v27.16b, v10.16b
 33dc4bc: 4eaa1d48     	mov	v8.16b, v10.16b
 33dc4c0: 4eaa1d56     	mov	v22.16b, v10.16b
 33dc4c4: 4eaa1d57     	mov	v23.16b, v10.16b
 33dc4c8: 4eaa1d58     	mov	v24.16b, v10.16b
 33dc4cc: 4eaa1d4b     	mov	v11.16b, v10.16b
 33dc4d0: 4eaa1d55     	mov	v21.16b, v10.16b
 33dc4d4: 4eaa1d54     	mov	v20.16b, v10.16b
 33dc4d8: 4eaa1d59     	mov	v25.16b, v10.16b
 33dc4dc: 4eaa1d4c     	mov	v12.16b, v10.16b
 33dc4e0: 4eaa1d53     	mov	v19.16b, v10.16b
 33dc4e4: 4eaa1d52     	mov	v18.16b, v10.16b
 33dc4e8: 4eaa1d51     	mov	v17.16b, v10.16b
 33dc4ec: 4eaa1d50     	mov	v16.16b, v10.16b
 33dc4f0: 4eaa1d4f     	mov	v15.16b, v10.16b
 33dc4f4: 4eaa1d4e     	mov	v14.16b, v10.16b
 33dc4f8: 4eaa1d4d     	mov	v13.16b, v10.16b
 33dc4fc: d503201f     	nop
 33dc500: 4f000400     	movi	v0.4s, #0x0
 33dc504: 8b001d20     	add	x0, x9, x0, lsl #7
 33dc508: ad03dbeb     	stp	q11, q22, [sp, #0x70]
 33dc50c: ad04abf5     	stp	q21, q10, [sp, #0x90]
 33dc510: 4ea01c07     	mov	v7.16b, v0.16b
 33dc514: 4ea01c06     	mov	v6.16b, v0.16b
 33dc518: 4ea01c05     	mov	v5.16b, v0.16b
 33dc51c: 4ea01c04     	mov	v4.16b, v0.16b
 33dc520: 4ea01c03     	mov	v3.16b, v0.16b
 33dc524: 4ea01c02     	mov	v2.16b, v0.16b
 33dc528: 4ea01c01     	mov	v1.16b, v0.16b
 33dc52c: d503201f     	nop
 33dc530: ad402c0a     	ldp	q10, q11, [x0]
 33dc534: ad425416     	ldp	q22, q21, [x0, #0x40]
 33dc538: 91020000     	add	x0, x0, #0x80
 33dc53c: 4e2ad421     	fadd	v1.4s, v1.4s, v10.4s
 33dc540: 3cda000a     	ldur	q10, [x0, #-0x60]
 33dc544: 4e2bd442     	fadd	v2.4s, v2.4s, v11.4s
 33dc548: 3cde000b     	ldur	q11, [x0, #-0x20]
 33dc54c: 4e2ad463     	fadd	v3.4s, v3.4s, v10.4s
 33dc550: 3cdb000a     	ldur	q10, [x0, #-0x50]
 33dc554: 4e36d4a5     	fadd	v5.4s, v5.4s, v22.4s
 33dc558: 4e35d4c6     	fadd	v6.4s, v6.4s, v21.4s
 33dc55c: 4e2ad484     	fadd	v4.4s, v4.4s, v10.4s
 33dc560: 3cdf000a     	ldur	q10, [x0, #-0x10]
 33dc564: 4e2bd4e7     	fadd	v7.4s, v7.4s, v11.4s
 33dc568: 4e2ad400     	fadd	v0.4s, v0.4s, v10.4s
 33dc56c: eb05001f     	cmp	x0, x5
 33dc570: 54fffe01     	b.ne	0x33dc530 <_ZN2at6native12_GLOBAL__N_120vectorized_inner_sumIfNS1_22InnerSumCastLoadPolicyINS_3vec6SVE12810VectorizedIfEES7_vEENS1_14CastLoadPolicyIffEENS1_19CastStoreAccumulateIffEEEEvPrPcllll+0x180>
 33dc574: ad43dbeb     	ldp	q11, q22, [sp, #0x70]
 33dc578: aa0603e0     	mov	x0, x6
 33dc57c: ad44abf5     	ldp	q21, q10, [sp, #0x90]
 33dc580: 4e21d5ad     	fadd	v13.4s, v13.4s, v1.4s
 33dc584: 4e22d5ce     	fadd	v14.4s, v14.4s, v2.4s
 33dc588: 4e23d5ef     	fadd	v15.4s, v15.4s, v3.4s
 33dc58c: 4e24d610     	fadd	v16.4s, v16.4s, v4.4s
 33dc590: 4e25d631     	fadd	v17.4s, v17.4s, v5.4s
 33dc594: 4e26d652     	fadd	v18.4s, v18.4s, v6.4s
 33dc598: 4e27d673     	fadd	v19.4s, v19.4s, v7.4s
 33dc59c: 4e20d58c     	fadd	v12.4s, v12.4s, v0.4s
 33dc5a0: ea06029f     	tst	x20, x6
 33dc5a4: 54000461     	b.ne	0x33dc630 <_ZN2at6native12_GLOBAL__N_120vectorized_inner_sumIfNS1_22InnerSumCastLoadPolicyINS_3vec6SVE12810VectorizedIfEES7_vEENS1_14CastLoadPolicyIffEENS1_19CastStoreAccumulateIffEEEEvPrPcllll+0x280>
 33dc5a8: 4e2dd739     	fadd	v25.4s, v25.4s, v13.4s
 33dc5ac: 4e2ed694     	fadd	v20.4s, v20.4s, v14.4s
 33dc5b0: 4e2fd6b5     	fadd	v21.4s, v21.4s, v15.4s
 33dc5b4: 4e30d56b     	fadd	v11.4s, v11.4s, v16.4s
 33dc5b8: 4e31d718     	fadd	v24.4s, v24.4s, v17.4s
 33dc5bc: 4e32d6f7     	fadd	v23.4s, v23.4s, v18.4s
 33dc5c0: 4e33d6d6     	fadd	v22.4s, v22.4s, v19.4s
 33dc5c4: 4e2cd508     	fadd	v8.4s, v8.4s, v12.4s
 33dc5c8: ea06017f     	tst	x11, x6
 33dc5cc: 54001341     	b.ne	0x33dc834 <_ZN2at6native12_GLOBAL__N_120vectorized_inner_sumIfNS1_22InnerSumCastLoadPolicyINS_3vec6SVE12810VectorizedIfEES7_vEENS1_14CastLoadPolicyIffEENS1_19CastStoreAccumulateIffEEEEvPrPcllll+0x484>
 33dc5d0: 4e28d79c     	fadd	v28.4s, v28.4s, v8.4s
 33dc5d4: 4f000408     	movi	v8.4s, #0x0
 33dc5d8: 4e39d77b     	fadd	v27.4s, v27.4s, v25.4s
 33dc5dc: 4e34d54a     	fadd	v10.4s, v10.4s, v20.4s
 33dc5e0: 4e35d75a     	fadd	v26.4s, v26.4s, v21.4s
 33dc5e4: 4e2bd7bd     	fadd	v29.4s, v29.4s, v11.4s
 33dc5e8: 4e38d529     	fadd	v9.4s, v9.4s, v24.4s
 33dc5ec: 4e37d7ff     	fadd	v31.4s, v31.4s, v23.4s
 33dc5f0: 4e36d7de     	fadd	v30.4s, v30.4s, v22.4s
 33dc5f4: 4ea81d17     	mov	v23.16b, v8.16b
 33dc5f8: 4ea81d16     	mov	v22.16b, v8.16b
 33dc5fc: 4ea81d18     	mov	v24.16b, v8.16b
 33dc600: 4ea81d0b     	mov	v11.16b, v8.16b
 33dc604: 4ea81d15     	mov	v21.16b, v8.16b
 33dc608: 4ea81d14     	mov	v20.16b, v8.16b
 33dc60c: 4ea81d19     	mov	v25.16b, v8.16b
 33dc610: 4ea81d0c     	mov	v12.16b, v8.16b
 33dc614: 4ea81d13     	mov	v19.16b, v8.16b
 33dc618: 4ea81d12     	mov	v18.16b, v8.16b
 33dc61c: 4ea81d11     	mov	v17.16b, v8.16b
 33dc620: 4ea81d10     	mov	v16.16b, v8.16b
 33dc624: 4ea81d0f     	mov	v15.16b, v8.16b
 33dc628: 4ea81d0e     	mov	v14.16b, v8.16b
 33dc62c: 4ea81d0d     	mov	v13.16b, v8.16b
 33dc630: 8b060146     	add	x6, x10, x6
 33dc634: 8b1500a5     	add	x5, x5, x21
 33dc638: eb0600ff     	cmp	x7, x6
 33dc63c: 54fff62a     	b.ge	0x33dc500 <_ZN2at6native12_GLOBAL__N_120vectorized_inner_sumIfNS1_22InnerSumCastLoadPolicyINS_3vec6SVE12810VectorizedIfEES7_vEENS1_14CastLoadPolicyIffEENS1_19CastStoreAccumulateIffEEEEvPrPcllll+0x150>
 33dc640: 4ebc1f80     	mov	v0.16b, v28.16b
 33dc644: f94013f5     	ldr	x21, [sp, #0x20]
 33dc648: 4eaa1d5c     	mov	v28.16b, v10.16b
 33dc64c: 4ea01c0a     	mov	v10.16b, v0.16b
 33dc650: eb0000ff     	cmp	x7, x0
 33dc654: 5400148d     	b.le	0x33dc8e4 <_ZN2at6native12_GLOBAL__N_120vectorized_inner_sumIfNS1_22InnerSumCastLoadPolicyINS_3vec6SVE12810VectorizedIfEES7_vEENS1_14CastLoadPolicyIffEENS1_19CastStoreAccumulateIffEEEEvPrPcllll+0x534>
 33dc658: 4f000403     	movi	v3.4s, #0x0
 33dc65c: 8b001d20     	add	x0, x9, x0, lsl #7
 33dc660: ad03dbeb     	stp	q11, q22, [sp, #0x70]
 33dc664: ad04f3f5     	stp	q21, q28, [sp, #0x90]
 33dc668: 4ea31c67     	mov	v7.16b, v3.16b
 33dc66c: 4ea31c66     	mov	v6.16b, v3.16b
 33dc670: 4ea31c65     	mov	v5.16b, v3.16b
 33dc674: 4ea31c62     	mov	v2.16b, v3.16b
 33dc678: 4ea31c64     	mov	v4.16b, v3.16b
 33dc67c: 4ea31c61     	mov	v1.16b, v3.16b
 33dc680: 4ea31c60     	mov	v0.16b, v3.16b
 33dc684: d503201f     	nop
 33dc688: ad40540b     	ldp	q11, q21, [x0]
 33dc68c: ad42581c     	ldp	q28, q22, [x0, #0x40]
 33dc690: 91020000     	add	x0, x0, #0x80
 33dc694: 4e2bd400     	fadd	v0.4s, v0.4s, v11.4s
 33dc698: 3cda000b     	ldur	q11, [x0, #-0x60]
 33dc69c: 4e35d421     	fadd	v1.4s, v1.4s, v21.4s
 33dc6a0: 3cde0015     	ldur	q21, [x0, #-0x20]
 33dc6a4: 4e2bd484     	fadd	v4.4s, v4.4s, v11.4s
 33dc6a8: 3cdb000b     	ldur	q11, [x0, #-0x50]
 33dc6ac: 4e3cd4a5     	fadd	v5.4s, v5.4s, v28.4s
 33dc6b0: 4e36d4c6     	fadd	v6.4s, v6.4s, v22.4s
 33dc6b4: 4e2bd442     	fadd	v2.4s, v2.4s, v11.4s
 33dc6b8: 3cdf000b     	ldur	q11, [x0, #-0x10]
 33dc6bc: 4e35d4e7     	fadd	v7.4s, v7.4s, v21.4s
 33dc6c0: 4e2bd463     	fadd	v3.4s, v3.4s, v11.4s
 33dc6c4: eb08001f     	cmp	x0, x8
 33dc6c8: 54fffe01     	b.ne	0x33dc688 <_ZN2at6native12_GLOBAL__N_120vectorized_inner_sumIfNS1_22InnerSumCastLoadPolicyINS_3vec6SVE12810VectorizedIfEES7_vEENS1_14CastLoadPolicyIffEENS1_19CastStoreAccumulateIffEEEEvPrPcllll+0x2d8>
 33dc6cc: ad43dbeb     	ldp	q11, q22, [sp, #0x70]
 33dc6d0: ad44f3f5     	ldp	q21, q28, [sp, #0x90]
 33dc6d4: 8b0901a5     	add	x5, x13, x9
 33dc6d8: 4e2dd400     	fadd	v0.4s, v0.4s, v13.4s
 33dc6dc: aa0803e0     	mov	x0, x8
 33dc6e0: 4e2ed42d     	fadd	v13.4s, v1.4s, v14.4s
 33dc6e4: 4e2fd484     	fadd	v4.4s, v4.4s, v15.4s
 33dc6e8: 4e30d44e     	fadd	v14.4s, v2.4s, v16.4s
 33dc6ec: 4e31d4af     	fadd	v15.4s, v5.4s, v17.4s
 33dc6f0: 4e32d4c6     	fadd	v6.4s, v6.4s, v18.4s
 33dc6f4: 4e33d4e2     	fadd	v2.4s, v7.4s, v19.4s
 33dc6f8: 4e2cd461     	fadd	v1.4s, v3.4s, v12.4s
 33dc6fc: 4e2bd5c5     	fadd	v5.4s, v14.4s, v11.4s
 33dc700: 4e39d400     	fadd	v0.4s, v0.4s, v25.4s
 33dc704: 4e37d4cb     	fadd	v11.4s, v6.4s, v23.4s
 33dc708: 4e28d421     	fadd	v1.4s, v1.4s, v8.4s
 33dc70c: 4e34d5a3     	fadd	v3.4s, v13.4s, v20.4s
 33dc710: 4e35d484     	fadd	v4.4s, v4.4s, v21.4s
 33dc714: 4e38d5e7     	fadd	v7.4s, v15.4s, v24.4s
 33dc718: 4e36d442     	fadd	v2.4s, v2.4s, v22.4s
 33dc71c: 4e3bd400     	fadd	v0.4s, v0.4s, v27.4s
 33dc720: 4e3cd463     	fadd	v3.4s, v3.4s, v28.4s
 33dc724: 4e3ad486     	fadd	v6.4s, v4.4s, v26.4s
 33dc728: 4e3dd4a5     	fadd	v5.4s, v5.4s, v29.4s
 33dc72c: 4e29d4e7     	fadd	v7.4s, v7.4s, v9.4s
 33dc730: 4e3fd568     	fadd	v8.4s, v11.4s, v31.4s
 33dc734: 4e3ed442     	fadd	v2.4s, v2.4s, v30.4s
 33dc738: 4e2ad421     	fadd	v1.4s, v1.4s, v10.4s
 33dc73c: eb1301ff     	cmp	x15, x19
 33dc740: 54000ced     	b.le	0x33dc8dc <_ZN2at6native12_GLOBAL__N_120vectorized_inner_sumIfNS1_22InnerSumCastLoadPolicyINS_3vec6SVE12810VectorizedIfEES7_vEENS1_14CastLoadPolicyIffEENS1_19CastStoreAccumulateIffEEEEvPrPcllll+0x52c>
 33dc744: d503201f     	nop
 33dc748: ad401009     	ldp	q9, q4, [x0]
 33dc74c: 91008000     	add	x0, x0, #0x20
 33dc750: 4e29d400     	fadd	v0.4s, v0.4s, v9.4s
 33dc754: 4e24d463     	fadd	v3.4s, v3.4s, v4.4s
 33dc758: eb05001f     	cmp	x0, x5
 33dc75c: 54ffff61     	b.ne	0x33dc748 <_ZN2at6native12_GLOBAL__N_120vectorized_inner_sumIfNS1_22InnerSumCastLoadPolicyINS_3vec6SVE12810VectorizedIfEES7_vEENS1_14CastLoadPolicyIffEENS1_19CastStoreAccumulateIffEEEEvPrPcllll+0x398>
 33dc760: aa0c03e0     	mov	x0, x12
 33dc764: 4e26d400     	fadd	v0.4s, v0.4s, v6.4s
 33dc768: d37ef405     	lsl	x5, x0, #2
 33dc76c: 4e23d4a3     	fadd	v3.4s, v5.4s, v3.4s
 33dc770: 4e27d400     	fadd	v0.4s, v0.4s, v7.4s
 33dc774: 4e28d463     	fadd	v3.4s, v3.4s, v8.4s
 33dc778: 4e22d400     	fadd	v0.4s, v0.4s, v2.4s
 33dc77c: 4e21d461     	fadd	v1.4s, v3.4s, v1.4s
 33dc780: eb05007f     	cmp	x3, x5
 33dc784: 54000a8d     	b.le	0x33dc8d4 <_ZN2at6native12_GLOBAL__N_120vectorized_inner_sumIfNS1_22InnerSumCastLoadPolicyINS_3vec6SVE12810VectorizedIfEES7_vEENS1_14CastLoadPolicyIffEENS1_19CastStoreAccumulateIffEEEEvPrPcllll+0x524>
 33dc788: 8b1e0106     	add	x6, x8, x30
 33dc78c: 0f000402     	movi	v2.2s, #0x0
 33dc790: 8b0010c6     	add	x6, x6, x0, lsl #4
 33dc794: d2800000     	mov	x0, #0x0                // =0
 33dc798: 8b060226     	add	x6, x17, x6
 33dc79c: cb050065     	sub	x5, x3, x5
 33dc7a0: 25a51fe0     	whilelo	p0.s, xzr, x5
 33dc7a4: d503201f     	nop
 33dc7a8: a54040c3     	ld1w	{ z3.s }, p0/z, [x6, x0, lsl #2]
 33dc7ac: 91001000     	add	x0, x0, #0x4
 33dc7b0: 65982062     	fadda	s2, p0, s2, z3.s
 33dc7b4: 25a51c00     	whilelo	p0.s, x0, x5
 33dc7b8: 54ffff81     	b.ne	0x33dc7a8 <_ZN2at6native12_GLOBAL__N_120vectorized_inner_sumIfNS1_22InnerSumCastLoadPolicyINS_3vec6SVE12810VectorizedIfEES7_vEENS1_14CastLoadPolicyIffEENS1_19CastStoreAccumulateIffEEEEvPrPcllll+0x3f8>
 33dc7bc: 5e0c0408     	mov	s8, v0.s[1]
 33dc7c0: bd4001c3     	ldr	s3, [x14]
 33dc7c4: 1e202842     	fadd	s2, s2, s0
 33dc7c8: 91000610     	add	x16, x16, #0x1
 33dc7cc: 5e140407     	mov	s7, v0.s[2]
 33dc7d0: 8b010129     	add	x9, x9, x1
 33dc7d4: 5e1c0400     	mov	s0, v0.s[3]
 33dc7d8: 8b010108     	add	x8, x8, x1
 33dc7dc: 5e0c0426     	mov	s6, v1.s[1]
 33dc7e0: 1e222902     	fadd	s2, s8, s2
 33dc7e4: 5e140425     	mov	s5, v1.s[2]
 33dc7e8: 5e1c0424     	mov	s4, v1.s[3]
 33dc7ec: 1e2228e2     	fadd	s2, s7, s2
 33dc7f0: 1e222800     	fadd	s0, s0, s2
 33dc7f4: 1e212800     	fadd	s0, s0, s1
 33dc7f8: 1e2028c0     	fadd	s0, s6, s0
 33dc7fc: 1e2028a0     	fadd	s0, s5, s0
 33dc800: 1e202880     	fadd	s0, s4, s0
 33dc804: 1e202860     	fadd	s0, s3, s0
 33dc808: bd0001c0     	str	s0, [x14]
 33dc80c: 8b0201ce     	add	x14, x14, x2
 33dc810: eb04021f     	cmp	x16, x4
 33dc814: 54ffe141     	b.ne	0x33dc43c <_ZN2at6native12_GLOBAL__N_120vectorized_inner_sumIfNS1_22InnerSumCastLoadPolicyINS_3vec6SVE12810VectorizedIfEES7_vEENS1_14CastLoadPolicyIffEENS1_19CastStoreAccumulateIffEEEEvPrPcllll+0x8c>
 33dc818: a94153f3     	ldp	x19, x20, [sp, #0x10]
 33dc81c: 6d4327e8     	ldp	d8, d9, [sp, #0x30]
 33dc820: 6d442fea     	ldp	d10, d11, [sp, #0x40]
 33dc824: 6d4537ec     	ldp	d12, d13, [sp, #0x50]
 33dc828: 6d463fee     	ldp	d14, d15, [sp, #0x60]
 33dc82c: a8cb7bfd     	ldp	x29, x30, [sp], #0xb0
 33dc830: d65f03c0     	ret
 33dc834: 4f00040c     	movi	v12.4s, #0x0
 33dc838: 4eac1d93     	mov	v19.16b, v12.16b
 33dc83c: 4eac1d92     	mov	v18.16b, v12.16b
 33dc840: 4eac1d91     	mov	v17.16b, v12.16b
 33dc844: 4eac1d90     	mov	v16.16b, v12.16b
 33dc848: 4eac1d8f     	mov	v15.16b, v12.16b
 33dc84c: 4eac1d8e     	mov	v14.16b, v12.16b
 33dc850: 4eac1d8d     	mov	v13.16b, v12.16b
 33dc854: 17ffff77     	b	0x33dc630 <_ZN2at6native12_GLOBAL__N_120vectorized_inner_sumIfNS1_22InnerSumCastLoadPolicyINS_3vec6SVE12810VectorizedIfEES7_vEENS1_14CastLoadPolicyIffEENS1_19CastStoreAccumulateIffEEEEvPrPcllll+0x280>
 33dc858: 4f00040a     	movi	v10.4s, #0x0
 33dc85c: d2800000     	mov	x0, #0x0                // =0
 33dc860: 4eaa1d5e     	mov	v30.16b, v10.16b
 33dc864: 4eaa1d5f     	mov	v31.16b, v10.16b
 33dc868: 4eaa1d49     	mov	v9.16b, v10.16b
 33dc86c: 4eaa1d5d     	mov	v29.16b, v10.16b
 33dc870: 4eaa1d5a     	mov	v26.16b, v10.16b
 33dc874: 4eaa1d5c     	mov	v28.16b, v10.16b
 33dc878: 4eaa1d5b     	mov	v27.16b, v10.16b
 33dc87c: 4eaa1d48     	mov	v8.16b, v10.16b
 33dc880: 4eaa1d56     	mov	v22.16b, v10.16b
 33dc884: 4eaa1d57     	mov	v23.16b, v10.16b
 33dc888: 4eaa1d58     	mov	v24.16b, v10.16b
 33dc88c: 4eaa1d4b     	mov	v11.16b, v10.16b
 33dc890: 4eaa1d55     	mov	v21.16b, v10.16b
 33dc894: 4eaa1d54     	mov	v20.16b, v10.16b
 33dc898: 4eaa1d59     	mov	v25.16b, v10.16b
 33dc89c: 4eaa1d4c     	mov	v12.16b, v10.16b
 33dc8a0: 4eaa1d53     	mov	v19.16b, v10.16b
 33dc8a4: 4eaa1d52     	mov	v18.16b, v10.16b
 33dc8a8: 4eaa1d51     	mov	v17.16b, v10.16b
 33dc8ac: 4eaa1d50     	mov	v16.16b, v10.16b
 33dc8b0: 4eaa1d4f     	mov	v15.16b, v10.16b
 33dc8b4: 4eaa1d4e     	mov	v14.16b, v10.16b
 33dc8b8: 4eaa1d4d     	mov	v13.16b, v10.16b
 33dc8bc: 17ffff65     	b	0x33dc650 <_ZN2at6native12_GLOBAL__N_120vectorized_inner_sumIfNS1_22InnerSumCastLoadPolicyINS_3vec6SVE12810VectorizedIfEES7_vEENS1_14CastLoadPolicyIffEENS1_19CastStoreAccumulateIffEEEEvPrPcllll+0x2a0>
 33dc8c0: d28001eb     	mov	x11, #0xf               // =15
 33dc8c4: d280020a     	mov	x10, #0x10              // =16
 33dc8c8: 52800094     	mov	w20, #0x4               // =4
 33dc8cc: d2800080     	mov	x0, #0x4                // =4
 33dc8d0: 17fffeea     	b	0x33dc478 <_ZN2at6native12_GLOBAL__N_120vectorized_inner_sumIfNS1_22InnerSumCastLoadPolicyINS_3vec6SVE12810VectorizedIfEES7_vEENS1_14CastLoadPolicyIffEENS1_19CastStoreAccumulateIffEEEEvPrPcllll+0xc8>
 33dc8d4: 0f000402     	movi	v2.2s, #0x0
 33dc8d8: 17ffffb9     	b	0x33dc7bc <_ZN2at6native12_GLOBAL__N_120vectorized_inner_sumIfNS1_22InnerSumCastLoadPolicyINS_3vec6SVE12810VectorizedIfEES7_vEENS1_14CastLoadPolicyIffEENS1_19CastStoreAccumulateIffEEEEvPrPcllll+0x40c>
 33dc8dc: aa1203e0     	mov	x0, x18
 33dc8e0: 17ffffa1     	b	0x33dc764 <_ZN2at6native12_GLOBAL__N_120vectorized_inner_sumIfNS1_22InnerSumCastLoadPolicyINS_3vec6SVE12810VectorizedIfEES7_vEENS1_14CastLoadPolicyIffEENS1_19CastStoreAccumulateIffEEEEvPrPcllll+0x3b4>
 33dc8e4: 4f000403     	movi	v3.4s, #0x0
 33dc8e8: 4ea31c67     	mov	v7.16b, v3.16b
 33dc8ec: 4ea31c66     	mov	v6.16b, v3.16b
 33dc8f0: 4ea31c65     	mov	v5.16b, v3.16b
 33dc8f4: 4ea31c62     	mov	v2.16b, v3.16b
 33dc8f8: 4ea31c64     	mov	v4.16b, v3.16b
 33dc8fc: 4ea31c61     	mov	v1.16b, v3.16b
 33dc900: 4ea31c60     	mov	v0.16b, v3.16b
 33dc904: 17ffff74     	b	0x33dc6d4 <_ZN2at6native12_GLOBAL__N_120vectorized_inner_sumIfNS1_22InnerSumCastLoadPolicyINS_3vec6SVE12810VectorizedIfEES7_vEENS1_14CastLoadPolicyIffEENS1_19CastStoreAccumulateIffEEEEvPrPcllll+0x324>
 33dc908: 4f00040b     	movi	v11.4s, #0x0
 33dc90c: d2800000     	mov	x0, #0x0                // =0
 33dc910: f94013f5     	ldr	x21, [sp, #0x20]
 33dc914: 4eab1d79     	mov	v25.16b, v11.16b
 33dc918: 4eab1d6c     	mov	v12.16b, v11.16b
 33dc91c: 4eab1d7c     	mov	v28.16b, v11.16b
 33dc920: 4eab1d73     	mov	v19.16b, v11.16b
 33dc924: 4eab1d72     	mov	v18.16b, v11.16b
 33dc928: 4eab1d71     	mov	v17.16b, v11.16b
 33dc92c: 4eab1d70     	mov	v16.16b, v11.16b
 33dc930: 4eab1d6f     	mov	v15.16b, v11.16b
 33dc934: 4eab1d6e     	mov	v14.16b, v11.16b
 33dc938: 4eab1d78     	mov	v24.16b, v11.16b
 33dc93c: 4eab1d6d     	mov	v13.16b, v11.16b
 33dc940: 4eab1d7b     	mov	v27.16b, v11.16b
 33dc944: 4eab1d7a     	mov	v26.16b, v11.16b
 33dc948: 4eab1d77     	mov	v23.16b, v11.16b
 33dc94c: 4eab1d7d     	mov	v29.16b, v11.16b
 33dc950: 4eab1d76     	mov	v22.16b, v11.16b
 33dc954: 4eab1d6a     	mov	v10.16b, v11.16b
 33dc958: 4eab1d7e     	mov	v30.16b, v11.16b
 33dc95c: 4eab1d7f     	mov	v31.16b, v11.16b
 33dc960: 4eab1d69     	mov	v9.16b, v11.16b
 33dc964: 4eab1d68     	mov	v8.16b, v11.16b
 33dc968: 4eab1d75     	mov	v21.16b, v11.16b
 33dc96c: 4eab1d74     	mov	v20.16b, v11.16b
 33dc970: 17ffff3a     	b	0x33dc658 <_ZN2at6native12_GLOBAL__N_120vectorized_inner_sumIfNS1_22InnerSumCastLoadPolicyINS_3vec6SVE12810VectorizedIfEES7_vEENS1_14CastLoadPolicyIffEENS1_19CastStoreAccumulateIffEEEEvPrPcllll+0x2a8>
