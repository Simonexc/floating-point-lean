0000000004fdc2c0 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll>:
 4fdc2c0:      	stp	x29, x30, [sp, #-0x70]!
 4fdc2c4:      	mov	x14, x3
 4fdc2c8:      	mov	x29, sp
 4fdc2cc:      	ldp	x0, x15, [x2]
 4fdc2d0:      	stp	x19, x20, [sp, #0x10]
 4fdc2d4:      	stp	x21, x22, [sp, #0x20]
 4fdc2d8:      	mov	x22, x4
 4fdc2dc:      	stp	x23, x24, [sp, #0x30]
 4fdc2e0:      	mov	x24, x1
 4fdc2e4:      	ldp	x20, x21, [x2, #0x10]
 4fdc2e8:      	cbz	x0, 0x4fdc308 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x48>
 4fdc2ec:      	cbnz	x20, 0x4fdc35c <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x9c>
 4fdc2f0:      	mov	x2, x15
 4fdc2f4:      	mov	x22, x3
 4fdc2f8:      	mov	x15, x21
 4fdc2fc:      	mov	x14, x4
 4fdc300:      	mov	x21, x2
 4fdc304:      	mov	x20, x0
 4fdc308:      	cmp	x15, #0x4
 4fdc30c:      	b.eq	0x4fdc33c <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x7c>
 4fdc310:      	cmp	x21, #0x4
 4fdc314:      	b.eq	0x4fdc700 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x440>
 4fdc318:      	cmp	x21, x15
 4fdc31c:      	b.le	0x4fdc3d0 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x110>
 4fdc320:      	cmp	x22, #0x0
 4fdc324:      	b.gt	0x4fdc5c8 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x308>
 4fdc328:      	ldp	x19, x20, [sp, #0x10]
 4fdc32c:      	ldp	x21, x22, [sp, #0x20]
 4fdc330:      	ldp	x23, x24, [sp, #0x30]
 4fdc334:      	ldp	x29, x30, [sp], #0x70
 4fdc338:      	ret
 4fdc33c:      	cmp	x14, #0x3
 4fdc340:      	b.gt	0x4fdc6b0 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x3f0>
 4fdc344:      	cmp	x21, #0x4
 4fdc348:      	b.ne	0x4fdc318 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x58>
 4fdc34c:      	cmp	x22, #0x3
 4fdc350:      	b.gt	0x4fdc6d8 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x418>
 4fdc354:      	mov	x23, #0x0               // =0
 4fdc358:      	b	0x4fdc4c0 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x200>
 4fdc35c:      	cmp	x4, #0x0
 4fdc360:      	b.le	0x4fdc328 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x68>
 4fdc364:      	ldp	x5, x8, [x1]
 4fdc368:      	mov	x4, #0x0                // =0
 4fdc36c:      	mov	x7, x5
 4fdc370:      	mov	x6, x8
 4fdc374:      	mov	x3, x6
 4fdc378:      	mov	x1, x7
 4fdc37c:      	mov	x2, #0x0                // =0
 4fdc380:      	cmp	x14, #0x0
 4fdc384:      	b.le	0x4fdc3ac <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0xec>
 4fdc388:      	ldr	s0, [x1]
 4fdc38c:      	add	x2, x2, #0x1
 4fdc390:      	ldr	s1, [x3]
 4fdc394:      	add	x3, x3, x15
 4fdc398:      	fadd	s0, s0, s1
 4fdc39c:      	str	s0, [x1]
 4fdc3a0:      	add	x1, x1, x0
 4fdc3a4:      	cmp	x14, x2
 4fdc3a8:      	b.ne	0x4fdc388 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0xc8>
 4fdc3ac:      	add	x4, x4, #0x1
 4fdc3b0:      	add	x7, x7, x20
 4fdc3b4:      	add	x6, x6, x21
 4fdc3b8:      	cmp	x4, x22
 4fdc3bc:      	b.ne	0x4fdc374 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0xb4>
 4fdc3c0:      	madd	x5, x20, x4, x5
 4fdc3c4:      	madd	x4, x21, x4, x8
 4fdc3c8:      	stp	x5, x4, [x24]
 4fdc3cc:      	b	0x4fdc328 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x68>
 4fdc3d0:      	cmp	x22, #0x3
 4fdc3d4:      	b.le	0x4fdc354 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x94>
 4fdc3d8:      	stp	x27, x28, [sp, #0x50]
 4fdc3dc:      	sub	x0, x22, #0x4
 4fdc3e0:      	lsl	x23, x20, #2
 4fdc3e4:      	ldp	x18, x28, [x24]
 4fdc3e8:      	stp	x25, x26, [sp, #0x40]
 4fdc3ec:      	and	x25, x0, #0xfffffffffffffffc
 4fdc3f0:      	add	x25, x25, #0x4
 4fdc3f4:      	lsl	x26, x21, #2
 4fdc3f8:      	mov	x27, #0x0               // =0
 4fdc3fc:      	str	x0, [sp, #0x68]
 4fdc400:      	add	x19, x18, x20, lsl #1
 4fdc404:      	nop
 4fdc408:      	mov	x1, x15
 4fdc40c:      	mov	x0, x28
 4fdc410:      	mov	x3, x14
 4fdc414:      	mov	x2, x21
 4fdc418:      	bl	0x4fbb7d0 <_ZN2at6native12_GLOBAL__N_113multi_row_sumIfLl4ENS1_14CastLoadPolicyIffEEEESt5arrayIT_XT0_EEPKclll>
 4fdc41c:      	fmov	w1, s0
 4fdc420:      	fmov	w4, s1
 4fdc424:      	mov	x3, #0x0                // =0
 4fdc428:      	ldr	s4, [x18]
 4fdc42c:      	fmov	w5, s2
 4fdc430:      	mov	x2, #0x0                // =0
 4fdc434:      	add	x27, x27, #0x4
 4fdc438:      	bfxil	x3, x1, #0, #32
 4fdc43c:      	fmov	w1, s3
 4fdc440:      	add	x28, x28, x26
 4fdc444:      	bfi	x3, x4, #32, #32
 4fdc448:      	fmov	d0, x3
 4fdc44c:      	bfxil	x2, x5, #0, #32
 4fdc450:      	sxtw	x0, w3
 4fdc454:      	fmov	d2, x0
 4fdc458:      	ushr	d1, d0, #0x20
 4fdc45c:      	bfi	x2, x1, #32, #32
 4fdc460:      	fadd	s4, s4, s2
 4fdc464:      	fmov	d0, x2
 4fdc468:      	sxtw	x0, w2
 4fdc46c:      	fmov	d3, x0
 4fdc470:      	ushr	d0, d0, #0x20
 4fdc474:      	str	s4, [x18]
 4fdc478:      	ldr	s2, [x18, x20]
 4fdc47c:      	fadd	s1, s2, s1
 4fdc480:      	str	s1, [x18, x20]
 4fdc484:      	add	x18, x18, x23
 4fdc488:      	ldr	s1, [x19]
 4fdc48c:      	fadd	s1, s1, s3
 4fdc490:      	str	s1, [x19]
 4fdc494:      	ldr	s1, [x19, x20]
 4fdc498:      	fadd	s0, s1, s0
 4fdc49c:      	str	s0, [x19, x20]
 4fdc4a0:      	add	x19, x19, x23
 4fdc4a4:      	cmp	x25, x27
 4fdc4a8:      	b.ne	0x4fdc408 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x148>
 4fdc4ac:      	ldr	x0, [sp, #0x68]
 4fdc4b0:      	ldp	x25, x26, [sp, #0x40]
 4fdc4b4:      	and	x23, x0, #0xfffffffffffffffc
 4fdc4b8:      	ldp	x27, x28, [sp, #0x50]
 4fdc4bc:      	add	x23, x23, #0x4
 4fdc4c0:      	cmp	x22, x23
 4fdc4c4:      	b.le	0x4fdc328 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x68>
 4fdc4c8:      	cmp	x14, #0x0
 4fdc4cc:      	stp	x27, x28, [sp, #0x50]
 4fdc4d0:      	add	x27, x14, #0x3
 4fdc4d4:      	csel	x27, x27, x14, lt
 4fdc4d8:      	stp	x25, x26, [sp, #0x40]
 4fdc4dc:      	lsl	x19, x15, #2
 4fdc4e0:      	ldp	x25, x26, [x24]
 4fdc4e4:      	asr	x18, x27, #2
 4fdc4e8:      	and	x27, x27, #0xfffffffffffffffc
 4fdc4ec:      	mul	x24, x18, x15
 4fdc4f0:      	madd	x25, x20, x23, x25
 4fdc4f4:      	madd	x26, x21, x23, x26
 4fdc4f8:      	lsl	x24, x24, #2
 4fdc4fc:      	mov	x0, x26
 4fdc500:      	mov	x3, x18
 4fdc504:      	mov	x2, x15
 4fdc508:      	mov	x1, x19
 4fdc50c:      	bl	0x4fbb7d0 <_ZN2at6native12_GLOBAL__N_113multi_row_sumIfLl4ENS1_14CastLoadPolicyIffEEEESt5arrayIT_XT0_EEPKclll>
 4fdc510:      	fmov	w0, s0
 4fdc514:      	fmov	w1, s1
 4fdc518:      	fmov	w2, s2
 4fdc51c:      	mov	x4, #0x0                // =0
 4fdc520:      	mov	x3, #0x0                // =0
 4fdc524:      	bfxil	x4, x0, #0, #32
 4fdc528:      	fmov	w0, s3
 4fdc52c:      	bfxil	x3, x2, #0, #32
 4fdc530:      	bfi	x4, x1, #32, #32
 4fdc534:      	bfi	x3, x0, #32, #32
 4fdc538:      	lsr	w0, w4, #0
 4fdc53c:      	fmov	d0, x0
 4fdc540:      	cmp	x27, x14
 4fdc544:      	b.ge	0x4fdc568 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x2a8>
 4fdc548:      	add	x2, x24, x26
 4fdc54c:      	mov	x1, x27
 4fdc550:      	ldr	s1, [x2]
 4fdc554:      	add	x1, x1, #0x1
 4fdc558:      	add	x2, x2, x15
 4fdc55c:      	fadd	s0, s0, s1
 4fdc560:      	cmp	x1, x14
 4fdc564:      	b.ne	0x4fdc550 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x290>
 4fdc568:      	fmov	d1, x4
 4fdc56c:      	sxtw	x0, w3
 4fdc570:      	fmov	d4, x0
 4fdc574:      	ldr	s3, [x25]
 4fdc578:      	ushr	d2, d1, #0x20
 4fdc57c:      	fmov	d1, x3
 4fdc580:      	add	x23, x23, #0x1
 4fdc584:      	add	x26, x26, x21
 4fdc588:      	ushr	d1, d1, #0x20
 4fdc58c:      	fadd	s0, s0, s2
 4fdc590:      	fadd	s0, s0, s4
 4fdc594:      	fadd	s0, s0, s1
 4fdc598:      	fadd	s0, s3, s0
 4fdc59c:      	str	s0, [x25]
 4fdc5a0:      	add	x25, x25, x20
 4fdc5a4:      	cmp	x22, x23
 4fdc5a8:      	b.ne	0x4fdc4fc <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x23c>
 4fdc5ac:      	ldp	x19, x20, [sp, #0x10]
 4fdc5b0:      	ldp	x21, x22, [sp, #0x20]
 4fdc5b4:      	ldp	x23, x24, [sp, #0x30]
 4fdc5b8:      	ldp	x25, x26, [sp, #0x40]
 4fdc5bc:      	ldp	x27, x28, [sp, #0x50]
 4fdc5c0:      	ldp	x29, x30, [sp], #0x70
 4fdc5c4:      	ret
 4fdc5c8:      	cmp	x14, #0x0
 4fdc5cc:      	add	x18, x14, #0x3
 4fdc5d0:      	csel	x18, x18, x14, lt
 4fdc5d4:      	stp	x27, x28, [sp, #0x50]
 4fdc5d8:      	lsl	x19, x15, #2
 4fdc5dc:      	asr	x27, x18, #2
 4fdc5e0:      	stp	x25, x26, [sp, #0x40]
 4fdc5e4:      	and	x18, x18, #0xfffffffffffffffc
 4fdc5e8:      	ldp	x23, x25, [x24]
 4fdc5ec:      	mul	x24, x27, x15
 4fdc5f0:      	mov	x26, #0x0               // =0
 4fdc5f4:      	lsl	x24, x24, #2
 4fdc5f8:      	mov	x0, x25
 4fdc5fc:      	mov	x2, x15
 4fdc600:      	mov	x1, x19
 4fdc604:      	mov	x3, x27
 4fdc608:      	bl	0x4fbb7d0 <_ZN2at6native12_GLOBAL__N_113multi_row_sumIfLl4ENS1_14CastLoadPolicyIffEEEESt5arrayIT_XT0_EEPKclll>
 4fdc60c:      	fmov	w0, s0
 4fdc610:      	fmov	w1, s1
 4fdc614:      	fmov	w2, s2
 4fdc618:      	mov	x5, #0x0                // =0
 4fdc61c:      	mov	x4, #0x0                // =0
 4fdc620:      	bfxil	x5, x0, #0, #32
 4fdc624:      	fmov	w0, s3
 4fdc628:      	bfxil	x4, x2, #0, #32
 4fdc62c:      	bfi	x5, x1, #32, #32
 4fdc630:      	bfi	x4, x0, #32, #32
 4fdc634:      	lsr	w0, w5, #0
 4fdc638:      	fmov	d0, x0
 4fdc63c:      	cmp	x18, x14
 4fdc640:      	b.ge	0x4fdc668 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x3a8>
 4fdc644:      	add	x2, x24, x25
 4fdc648:      	mov	x1, x18
 4fdc64c:      	nop
 4fdc650:      	ldr	s1, [x2]
 4fdc654:      	add	x1, x1, #0x1
 4fdc658:      	add	x2, x2, x15
 4fdc65c:      	fadd	s0, s0, s1
 4fdc660:      	cmp	x1, x14
 4fdc664:      	b.ne	0x4fdc650 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x390>
 4fdc668:      	fmov	d1, x5
 4fdc66c:      	sxtw	x0, w4
 4fdc670:      	fmov	d4, x0
 4fdc674:      	ldr	s3, [x23]
 4fdc678:      	ushr	d2, d1, #0x20
 4fdc67c:      	fmov	d1, x4
 4fdc680:      	add	x26, x26, #0x1
 4fdc684:      	add	x25, x25, x21
 4fdc688:      	ushr	d1, d1, #0x20
 4fdc68c:      	fadd	s0, s0, s2
 4fdc690:      	fadd	s0, s0, s4
 4fdc694:      	fadd	s0, s0, s1
 4fdc698:      	fadd	s0, s3, s0
 4fdc69c:      	str	s0, [x23]
 4fdc6a0:      	add	x23, x23, x20
 4fdc6a4:      	cmp	x26, x22
 4fdc6a8:      	b.eq	0x4fdc5ac <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x2ec>
 4fdc6ac:      	b	0x4fdc5f8 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x338>
 4fdc6b0:      	mov	x4, x22
 4fdc6b4:      	mov	x2, x20
 4fdc6b8:      	ldp	x19, x20, [sp, #0x10]
 4fdc6bc:      	mov	x1, x21
 4fdc6c0:      	ldp	x21, x22, [sp, #0x20]
 4fdc6c4:      	mov	x0, x24
 4fdc6c8:      	ldp	x23, x24, [sp, #0x30]
 4fdc6cc:      	mov	x3, x14
 4fdc6d0:      	ldp	x29, x30, [sp], #0x70
 4fdc6d4:      	b	0x4fc2720 <_ZN2at6native12_GLOBAL__N_120vectorized_inner_sumIfNS1_22InnerSumCastLoadPolicyINS_3vec7DEFAULT10VectorizedIfEES7_vEENS1_14CastLoadPolicyIffEENS1_19CastStoreAccumulateIffEEEEvPrPcllll>
 4fdc6d8:      	mov	x4, x22
 4fdc6dc:      	mov	x2, x20
 4fdc6e0:      	ldp	x19, x20, [sp, #0x10]
 4fdc6e4:      	mov	x0, x24
 4fdc6e8:      	ldp	x21, x22, [sp, #0x20]
 4fdc6ec:      	mov	x3, x14
 4fdc6f0:      	ldp	x23, x24, [sp, #0x30]
 4fdc6f4:      	mov	x1, x15
 4fdc6f8:      	ldp	x29, x30, [sp], #0x70
 4fdc6fc:      	b	0x4fcc1a0 <_ZN2at6native12_GLOBAL__N_120vectorized_outer_sumIfNS1_22OuterSumCastLoadPolicyINS_3vec7DEFAULT10VectorizedIfEES7_vEENS1_14CastLoadPolicyIffEENS1_19CastStoreAccumulateIffEEEEvPrPcllll>
 4fdc700:      	cmp	x22, #0x3
 4fdc704:      	b.gt	0x4fdc6d8 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x418>
 4fdc708:      	cmp	x15, #0x3
 4fdc70c:      	b.le	0x4fdc320 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x60>
 4fdc710:      	mov	x23, #0x0               // =0
 4fdc714:      	b	0x4fdc4c0 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x200>
