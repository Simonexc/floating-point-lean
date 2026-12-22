# What `VisT1V2_SVE128` promises: a plain-language review for approval

> **Corrected after approval (2026-12-22).** The version the owner read (c50e2c4) had four mistakes, found by the
> independent reviews of the Phase 2 proof. The Lean statement was not affected and has not changed.
> 1. It said T1 implies the "**approved** binary contract v2.2". Only the **model-level** contract v2.2 is approved.
>    The binary-level one (`VisContractV2_2_SVE128`) is still **proposed**.
> 2. It said the scalar tail is the last n mod **4** elements. It is the last n mod **8**.
> 3. It said all memory regions are separate from each other. The two read-only ones (pointer array, input) may
>    overlap. The output word and the stack frame are separate from everything else.
> 4. It said other memory is "untouched". The statement is about the state at return: other memory then holds what it
>    held before. A write that is undone before the return is not excluded.

**Statement:** `VisT1V2_SVE128 code` (`lean/FPLean/Kernels/TorchSum/T1V2.lean:56`). Status when written: **PROPOSED**; approved at Checkpoint 2 (`reports/decisions/2026-12-22-checkpoint2.md`).
**Why it matters:** Phase 2 proves this statement for the pinned bytes of PyTorch 2.16.0's SVE128 `vectorized_inner_sum<float>`. If it is approved, it is frozen like the CP1 statements, under `approved/cp2`.

## 1. The promise in one paragraph

Assume the function's bytes are loaded as executable code, 4-byte aligned, below 2^48. Take any float32 array of length n with 4 ≤ n < 2^61 (any bit patterns, NaN and ∞ included) and any starting value `o` in the output word. If the function is called correctly on a machine with 128-bit SVE, then **every execution finishes without a fault, and**:
1. **The output word holds exactly** `o ⊕ inner`. Here `inner` is the float32 sum in exactly the order of the model `vecInnerSum .neonWheel n`, and every ⊕ is IEEE-754 binary32 round-to-nearest-even addition with Arm's NaN rules. The result is bit-exact, NaN payloads included.
2. **FPSR equals its entry value ORed with exactly the exception flags** of those additions. No flag is cleared, and none is added beyond the ones the additions raise.
3. **Nothing else the caller owns is disturbed.** The pointer array and the input are unchanged. The function uses only its 176-byte stack frame as scratch. `sp` and every callee-saved register (x19–x29, d8–d15) are restored, and at return the caller's other memory holds what it held at entry.

In torch.sum the output is pre-filled with +0, so the stored result is `+0 ⊕ inner`. The statement allows any `o` because the binary accumulates into `*out`.

## 2. The model it is measured against

`innerTree .neonWheel n` (`Kernels/TorchSum/Schedule.lean`) is the exact addition tree of the kernel's C++ source as compiled. It has these parts:
- **Main loop:** 32 running sums (8 vectors of 4 lanes), one row of 32 floats per iteration.
- **4-level cascade:** every 2^lp rows, level 0 is folded into level 1, and so on up to level 3 (`Schedule.promote`).
- **Leftover rows**, then the levels combined, as `((L0 + L1) + L2) + L3` per accumulator.
- **2-vector tail loop**, then a fold of the accumulators.
- **Scalar tail** (the last n mod 8 elements, by SVE `FADDA` in order from +0).
- **Horizontal reduction** of 8 lanes, with the operand order that the code uses (columns 1, 2, 3, 5, 6 and 7 swapped).
- **Final addition** `o ⊕ inner`.

The model was recovered from the source in Phase 0 and approved at Checkpoint 1. It was differential-tested against real ARM hardware with zero mismatches before any proof. The integration spike's review traced its operand order against the instructions and found no difference.

**A proved consequence.** `visContractV2_2_SVE128_of_visT1V2` (`Proofs/ContractV2_2.lean:307`) shows that this statement implies the binary contract v2.2 (**proposed**), which applies the **approved** model-level contract v2.2 to the binary: the error bound (for inputs that meet the contract's conditions) and the special-value rules.

## 3. What the caller must provide (the hypotheses)

| Hypothesis | What it means | Where |
|---|---|---|
| Arguments | `x0` = pointer to `[outP, inP]`, `x3 = n`, `x4 = 1` (one row); `x1` and `x2` can be anything | `visPre` |
| Input bounds | 4 ≤ n < 2^61, and the input range does not wrap around 2^64 | `visPre` |
| Memory | the pointer array and the input are readable; the output word is read-write and holds `o`; 176 bytes below `sp` are writable; the output word and the stack bytes are separate from everything else (the two read-only regions may overlap) | `visPre` (separating conjunction) |
| Call | AAPCS64 entry: `pc` at `entry`, 16-byte aligned `sp`; "return" means reaching the address `x30` held at entry with `sp` restored | `AapcsEntry`, `Returned`, T-4 |
| Process | 48-bit user address space, signal-mask invariant, unlimited resource limits | `WellFormedEntry`, T-4 |
| Machine | SVE vector length 128 bits | `VL128` |
| FP mode | FPCR = 0 (round-to-nearest-even, no flush-to-zero, no default-NaN, no traps) | built into the ISA model (T-2) and assumed at entry (T-9, still *proposed*) |
| Code | the given bytes are mapped read-execute at `entry` | `VisCodeAt` |

## 4. What it does not say

These were all decided or recorded at Checkpoint 1; none is new.
- **Eventual, not first, return** (decision 3). The statement says every execution *reaches* a correct returned state. It does not say that the first time the function returns is that state. That stronger guarantee is the separate "first-return corollary" (6–12 h). Two things stay unproved even after that corollary: that execution stays inside the code region (3b), and that a real `ret` instruction ran (3c). Both are accepted residuals.
- **Trusted CPU model.** The meaning of every instruction comes from the vendor's ARM model (T-2) plus our 2-instruction extension for vector `FADD` and `FADDA` (T-3). Both are cross-checked against hardware, but both are trusted.
- **FPCR ≠ 0 is not covered.** For example, `torch.set_flush_denormal(True)` sets flush-to-zero, and the result can then differ.
- **n < 4 and n = 0 are outside it.** Those inputs run `row_sum` (decision 9) or no kernel at all, which are trusted rows T-6f and T-6b, unless you fund `row_sum`.
- **The surrounding dispatch is outside it.** How `torch.sum` reaches this function (one contiguous row, one thread, pre-filled output) is covered by trusted rows T-6a–f, which are still proposed.
- **Inputs above about 2^46 elements are vacuous.** They cannot fit in a 48-bit address space, so the statement says nothing useful there.
- **It is versioned.** It names this wheel's schedule. A new PyTorch build that changes the code or the order needs a new statement. The approved contract v2.2 does not name the order and stays stable.
- **The DEFAULT (non-SVE) binary has its own statement,** `VisT1V2_DEFAULT`, which is not part of this approval.

## 5. Choices to make when approving

1. **Approve `VisT1V2_SVE128` as written** (recommended). It is the statement the integration skeleton already proves from region facts, and it implies the binary form of the approved model-level contract.
2. **How `code` is fixed.** The final theorem should be `VisT1V2_SVE128 pinnedCode`, where `pinnedCode` is the 0x5c4 bytes of the pinned wheel at 0x33dc3b0. Phase 2 would prove the nine code-word facts directly on those bytes (recommended: cheap, and adds no hypothesis), rather than assume that `code` is the pinned image.
3. **Unchanged open items:** whether to verify `row_sum` (8–16 h) or trust T-6f, and the first-return statement's shape once it is proposed.
