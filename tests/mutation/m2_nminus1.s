// Mutant m2_nminus1 of kernels/spike_sum/sum.o: off-by-one: extra 'sub x1, x1, #1' before the loop (n-1 iterations, last element dropped)
	.text
	.globl	sum
	.p2align	2
	.type	sum,@function
sum:
	movi	d0, #0000000000000000
	sub	x1, x1, #1
	cbz	x1, .LBB0_2
.LBB0_1:
	ldr	s1, [x0], #4
	subs	x1, x1, #1
	fadd	s0, s0, s1
	b.ne	.LBB0_1
.LBB0_2:
	ret
.Lfunc_end0:
	.size	sum, .Lfunc_end0-sum
