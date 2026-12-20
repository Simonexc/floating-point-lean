00000000033f70c0 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll>:
 33f70c0:      	stp	x29, x30, [sp, #-0x70]!
 33f70c4:      	mov	x14, x3
 33f70c8:      	mov	x29, sp
 33f70cc:      	ldp	x0, x15, [x2]
 33f70d0:      	stp	x19, x20, [sp, #0x10]
 33f70d4:      	stp	x21, x22, [sp, #0x20]
 33f70d8:      	mov	x22, x4
 33f70dc:      	stp	x23, x24, [sp, #0x30]
 33f70e0:      	mov	x24, x1
 33f70e4:      	ldp	x20, x21, [x2, #0x10]
 33f70e8:      	cbz	x0, 0x33f7108 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x48>
 33f70ec:      	cbnz	x20, 0x33f715c <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x9c>
 33f70f0:      	mov	x2, x15
 33f70f4:      	mov	x22, x3
 33f70f8:      	mov	x15, x21
 33f70fc:      	mov	x14, x4
 33f7100:      	mov	x21, x2
 33f7104:      	mov	x20, x0
 33f7108:      	cmp	x15, #0x4
 33f710c:      	b.eq	0x33f713c <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x7c>
 33f7110:      	cmp	x21, #0x4
 33f7114:      	b.eq	0x33f7500 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x440>
 33f7118:      	cmp	x21, x15
 33f711c:      	b.le	0x33f71d0 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x110>
 33f7120:      	cmp	x22, #0x0
 33f7124:      	b.gt	0x33f73c8 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x308>
 33f7128:      	ldp	x19, x20, [sp, #0x10]
 33f712c:      	ldp	x21, x22, [sp, #0x20]
 33f7130:      	ldp	x23, x24, [sp, #0x30]
 33f7134:      	ldp	x29, x30, [sp], #0x70
 33f7138:      	ret
 33f713c:      	cmp	x14, #0x3
 33f7140:      	b.gt	0x33f74b0 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x3f0>
 33f7144:      	cmp	x21, #0x4
 33f7148:      	b.ne	0x33f7118 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x58>
 33f714c:      	cmp	x22, #0x3
 33f7150:      	b.gt	0x33f74d8 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x418>
 33f7154:      	mov	x23, #0x0               // =0
 33f7158:      	b	0x33f72c0 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x200>
 33f715c:      	cmp	x4, #0x0
 33f7160:      	b.le	0x33f7128 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x68>
 33f7164:      	ldp	x5, x8, [x1]
 33f7168:      	mov	x4, #0x0                // =0
 33f716c:      	mov	x7, x5
 33f7170:      	mov	x6, x8
 33f7174:      	mov	x3, x6
 33f7178:      	mov	x1, x7
 33f717c:      	mov	x2, #0x0                // =0
 33f7180:      	cmp	x14, #0x0
 33f7184:      	b.le	0x33f71ac <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0xec>
 33f7188:      	ldr	s0, [x1]
 33f718c:      	add	x2, x2, #0x1
 33f7190:      	ldr	s1, [x3]
 33f7194:      	add	x3, x3, x15
 33f7198:      	fadd	s0, s0, s1
 33f719c:      	str	s0, [x1]
 33f71a0:      	add	x1, x1, x0
 33f71a4:      	cmp	x14, x2
 33f71a8:      	b.ne	0x33f7188 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0xc8>
 33f71ac:      	add	x4, x4, #0x1
 33f71b0:      	add	x7, x7, x20
 33f71b4:      	add	x6, x6, x21
 33f71b8:      	cmp	x4, x22
 33f71bc:      	b.ne	0x33f7174 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0xb4>
 33f71c0:      	madd	x5, x20, x4, x5
 33f71c4:      	madd	x4, x21, x4, x8
 33f71c8:      	stp	x5, x4, [x24]
 33f71cc:      	b	0x33f7128 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x68>
 33f71d0:      	cmp	x22, #0x3
 33f71d4:      	b.le	0x33f7154 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x94>
 33f71d8:      	stp	x27, x28, [sp, #0x50]
 33f71dc:      	sub	x0, x22, #0x4
 33f71e0:      	lsl	x23, x20, #2
 33f71e4:      	ldp	x18, x28, [x24]
 33f71e8:      	stp	x25, x26, [sp, #0x40]
 33f71ec:      	and	x25, x0, #0xfffffffffffffffc
 33f71f0:      	add	x25, x25, #0x4
 33f71f4:      	lsl	x26, x21, #2
 33f71f8:      	mov	x27, #0x0               // =0
 33f71fc:      	str	x0, [sp, #0x68]
 33f7200:      	add	x19, x18, x20, lsl #1
 33f7204:      	nop
 33f7208:      	mov	x1, x15
 33f720c:      	mov	x0, x28
 33f7210:      	mov	x3, x14
 33f7214:      	mov	x2, x21
 33f7218:      	bl	0x33d4e10 <_ZN2at6native12_GLOBAL__N_113multi_row_sumIfLl4ENS1_14CastLoadPolicyIffEEEESt5arrayIT_XT0_EEPKclll>
 33f721c:      	fmov	w1, s0
 33f7220:      	fmov	w4, s1
 33f7224:      	mov	x3, #0x0                // =0
 33f7228:      	ldr	s4, [x18]
 33f722c:      	fmov	w5, s2
 33f7230:      	mov	x2, #0x0                // =0
 33f7234:      	add	x27, x27, #0x4
 33f7238:      	bfxil	x3, x1, #0, #32
 33f723c:      	fmov	w1, s3
 33f7240:      	add	x28, x28, x26
 33f7244:      	bfi	x3, x4, #32, #32
 33f7248:      	fmov	d0, x3
 33f724c:      	bfxil	x2, x5, #0, #32
 33f7250:      	sxtw	x0, w3
 33f7254:      	fmov	d2, x0
 33f7258:      	ushr	d1, d0, #0x20
 33f725c:      	bfi	x2, x1, #32, #32
 33f7260:      	fadd	s4, s4, s2
 33f7264:      	fmov	d0, x2
 33f7268:      	sxtw	x0, w2
 33f726c:      	fmov	d3, x0
 33f7270:      	ushr	d0, d0, #0x20
 33f7274:      	str	s4, [x18]
 33f7278:      	ldr	s2, [x18, x20]
 33f727c:      	fadd	s1, s2, s1
 33f7280:      	str	s1, [x18, x20]
 33f7284:      	add	x18, x18, x23
 33f7288:      	ldr	s1, [x19]
 33f728c:      	fadd	s1, s1, s3
 33f7290:      	str	s1, [x19]
 33f7294:      	ldr	s1, [x19, x20]
 33f7298:      	fadd	s0, s1, s0
 33f729c:      	str	s0, [x19, x20]
 33f72a0:      	add	x19, x19, x23
 33f72a4:      	cmp	x27, x25
 33f72a8:      	b.ne	0x33f7208 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x148>
 33f72ac:      	ldr	x0, [sp, #0x68]
 33f72b0:      	ldp	x25, x26, [sp, #0x40]
 33f72b4:      	and	x23, x0, #0xfffffffffffffffc
 33f72b8:      	ldp	x27, x28, [sp, #0x50]
 33f72bc:      	add	x23, x23, #0x4
 33f72c0:      	cmp	x22, x23
 33f72c4:      	b.le	0x33f7128 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x68>
 33f72c8:      	cmp	x14, #0x0
 33f72cc:      	stp	x27, x28, [sp, #0x50]
 33f72d0:      	add	x27, x14, #0x3
 33f72d4:      	csel	x27, x27, x14, lt
 33f72d8:      	stp	x25, x26, [sp, #0x40]
 33f72dc:      	lsl	x19, x15, #2
 33f72e0:      	ldp	x25, x26, [x24]
 33f72e4:      	asr	x18, x27, #2
 33f72e8:      	and	x27, x27, #0xfffffffffffffffc
 33f72ec:      	mul	x24, x18, x15
 33f72f0:      	madd	x25, x20, x23, x25
 33f72f4:      	madd	x26, x21, x23, x26
 33f72f8:      	lsl	x24, x24, #2
 33f72fc:      	mov	x0, x26
 33f7300:      	mov	x3, x18
 33f7304:      	mov	x2, x15
 33f7308:      	mov	x1, x19
 33f730c:      	bl	0x33d4e10 <_ZN2at6native12_GLOBAL__N_113multi_row_sumIfLl4ENS1_14CastLoadPolicyIffEEEESt5arrayIT_XT0_EEPKclll>
 33f7310:      	fmov	w0, s0
 33f7314:      	fmov	w1, s1
 33f7318:      	fmov	w2, s2
 33f731c:      	mov	x4, #0x0                // =0
 33f7320:      	mov	x3, #0x0                // =0
 33f7324:      	bfxil	x4, x0, #0, #32
 33f7328:      	fmov	w0, s3
 33f732c:      	bfxil	x3, x2, #0, #32
 33f7330:      	bfi	x4, x1, #32, #32
 33f7334:      	bfi	x3, x0, #32, #32
 33f7338:      	lsr	w0, w4, #0
 33f733c:      	fmov	d0, x0
 33f7340:      	cmp	x27, x14
 33f7344:      	b.ge	0x33f7368 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x2a8>
 33f7348:      	add	x2, x24, x26
 33f734c:      	mov	x1, x27
 33f7350:      	ldr	s1, [x2]
 33f7354:      	add	x1, x1, #0x1
 33f7358:      	add	x2, x2, x15
 33f735c:      	fadd	s0, s0, s1
 33f7360:      	cmp	x1, x14
 33f7364:      	b.ne	0x33f7350 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x290>
 33f7368:      	fmov	d1, x4
 33f736c:      	sxtw	x0, w3
 33f7370:      	fmov	d4, x0
 33f7374:      	ldr	s3, [x25]
 33f7378:      	ushr	d2, d1, #0x20
 33f737c:      	fmov	d1, x3
 33f7380:      	add	x23, x23, #0x1
 33f7384:      	add	x26, x26, x21
 33f7388:      	ushr	d1, d1, #0x20
 33f738c:      	fadd	s0, s0, s2
 33f7390:      	fadd	s0, s0, s4
 33f7394:      	fadd	s0, s0, s1
 33f7398:      	fadd	s0, s3, s0
 33f739c:      	str	s0, [x25]
 33f73a0:      	add	x25, x25, x20
 33f73a4:      	cmp	x22, x23
 33f73a8:      	b.ne	0x33f72fc <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x23c>
 33f73ac:      	ldp	x19, x20, [sp, #0x10]
 33f73b0:      	ldp	x21, x22, [sp, #0x20]
 33f73b4:      	ldp	x23, x24, [sp, #0x30]
 33f73b8:      	ldp	x25, x26, [sp, #0x40]
 33f73bc:      	ldp	x27, x28, [sp, #0x50]
 33f73c0:      	ldp	x29, x30, [sp], #0x70
 33f73c4:      	ret
 33f73c8:      	cmp	x14, #0x0
 33f73cc:      	add	x18, x14, #0x3
 33f73d0:      	csel	x18, x18, x14, lt
 33f73d4:      	stp	x27, x28, [sp, #0x50]
 33f73d8:      	lsl	x19, x15, #2
 33f73dc:      	asr	x27, x18, #2
 33f73e0:      	stp	x25, x26, [sp, #0x40]
 33f73e4:      	and	x18, x18, #0xfffffffffffffffc
 33f73e8:      	ldp	x23, x25, [x24]
 33f73ec:      	mul	x24, x27, x15
 33f73f0:      	mov	x26, #0x0               // =0
 33f73f4:      	lsl	x24, x24, #2
 33f73f8:      	mov	x0, x25
 33f73fc:      	mov	x2, x15
 33f7400:      	mov	x1, x19
 33f7404:      	mov	x3, x27
 33f7408:      	bl	0x33d4e10 <_ZN2at6native12_GLOBAL__N_113multi_row_sumIfLl4ENS1_14CastLoadPolicyIffEEEESt5arrayIT_XT0_EEPKclll>
 33f740c:      	fmov	w0, s0
 33f7410:      	fmov	w1, s1
 33f7414:      	fmov	w2, s2
 33f7418:      	mov	x5, #0x0                // =0
 33f741c:      	mov	x4, #0x0                // =0
 33f7420:      	bfxil	x5, x0, #0, #32
 33f7424:      	fmov	w0, s3
 33f7428:      	bfxil	x4, x2, #0, #32
 33f742c:      	bfi	x5, x1, #32, #32
 33f7430:      	bfi	x4, x0, #32, #32
 33f7434:      	lsr	w0, w5, #0
 33f7438:      	fmov	d0, x0
 33f743c:      	cmp	x18, x14
 33f7440:      	b.ge	0x33f7468 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x3a8>
 33f7444:      	add	x2, x24, x25
 33f7448:      	mov	x1, x18
 33f744c:      	nop
 33f7450:      	ldr	s1, [x2]
 33f7454:      	add	x1, x1, #0x1
 33f7458:      	add	x2, x2, x15
 33f745c:      	fadd	s0, s0, s1
 33f7460:      	cmp	x1, x14
 33f7464:      	b.ne	0x33f7450 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x390>
 33f7468:      	fmov	d1, x5
 33f746c:      	sxtw	x0, w4
 33f7470:      	fmov	d4, x0
 33f7474:      	ldr	s3, [x23]
 33f7478:      	ushr	d2, d1, #0x20
 33f747c:      	fmov	d1, x4
 33f7480:      	add	x26, x26, #0x1
 33f7484:      	add	x25, x25, x21
 33f7488:      	ushr	d1, d1, #0x20
 33f748c:      	fadd	s0, s0, s2
 33f7490:      	fadd	s0, s0, s4
 33f7494:      	fadd	s0, s0, s1
 33f7498:      	fadd	s0, s3, s0
 33f749c:      	str	s0, [x23]
 33f74a0:      	add	x23, x23, x20
 33f74a4:      	cmp	x26, x22
 33f74a8:      	b.eq	0x33f73ac <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x2ec>
 33f74ac:      	b	0x33f73f8 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x338>
 33f74b0:      	mov	x4, x22
 33f74b4:      	mov	x2, x20
 33f74b8:      	ldp	x19, x20, [sp, #0x10]
 33f74bc:      	mov	x1, x21
 33f74c0:      	ldp	x21, x22, [sp, #0x20]
 33f74c4:      	mov	x0, x24
 33f74c8:      	ldp	x23, x24, [sp, #0x30]
 33f74cc:      	mov	x3, x14
 33f74d0:      	ldp	x29, x30, [sp], #0x70
 33f74d4:      	b	0x33dc3b0 <_ZN2at6native12_GLOBAL__N_120vectorized_inner_sumIfNS1_22InnerSumCastLoadPolicyINS_3vec6SVE12810VectorizedIfEES7_vEENS1_14CastLoadPolicyIffEENS1_19CastStoreAccumulateIffEEEEvPrPcllll>
 33f74d8:      	mov	x4, x22
 33f74dc:      	mov	x2, x20
 33f74e0:      	ldp	x19, x20, [sp, #0x10]
 33f74e4:      	mov	x0, x24
 33f74e8:      	ldp	x21, x22, [sp, #0x20]
 33f74ec:      	mov	x3, x14
 33f74f0:      	ldp	x23, x24, [sp, #0x30]
 33f74f4:      	mov	x1, x15
 33f74f8:      	ldp	x29, x30, [sp], #0x70
 33f74fc:      	b	0x33e6340 <_ZN2at6native12_GLOBAL__N_120vectorized_outer_sumIfNS1_22OuterSumCastLoadPolicyINS_3vec6SVE12810VectorizedIfEES7_vEENS1_14CastLoadPolicyIffEENS1_19CastStoreAccumulateIffEEEEvPrPcllll>
 33f7500:      	cmp	x22, #0x3
 33f7504:      	b.gt	0x33f74d8 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x418>
 33f7508:      	cmp	x15, #0x3
 33f750c:      	b.le	0x33f7120 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x60>
 33f7510:      	mov	x23, #0x0               // =0
 33f7514:      	b	0x33f72c0 <_ZN3c1012function_refIFvPPcPKlllEE11callback_fnIZN2at6native12_GLOBAL__N_111cascade_sumINSA_11IdentityMapEffEEvRNS8_14TensorIteratorEbEUlS2_S4_llE_EEvlS2_S4_ll+0x200>
