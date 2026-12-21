// Mutant m4_wrongreg of kernels/spike_sum/sum.o: wrong destination register: fadd s1, s0, s1 (accumulator never updated)
	.text
	.globl	sum
	.p2align	2
	.type	sum,@function
sum:
	movi	d0, #0000000000000000
	cbz	x1, .LBB0_2
.LBB0_1:
	ldr	s1, [x0], #4
	subs	x1, x1, #1
	fadd	s1, s0, s1
	b.ne	.LBB0_1
.LBB0_2:
	ret
.Lfunc_end0:
	.size	sum, .Lfunc_end0-sum
