import FPLean.Spikes.Sum.Spec

/-!
# Reusable lemmas for the `sum` spikes

Pure facts about the IEEE reference model and the memory image (`floatBytes`), plus the shape
of the function post-condition produced by `AbiCallOk.of_exact_stack` for `sumSpec`.
Shared by `Sum/Proof.lean` (clang -O2) and `SumUnroll2/Proof.lean` (unroll pragma variant).
-/

set_option autoImplicit false

namespace FPLean.Spikes.Sum

open AsmCore Arm64 Arm64.Process AtomSep AtomSep.ObjLink

/-- Post-condition of the whole function, as produced by `AbiCallOk.of_exact_stack`. -/
abbrev sumPost (xs : List (BitVec 32)) (x : BitVec 64) (dq : Dfrac) (rb0 : MachineRegs) :
    BitVec 64 → SepProp := fun pc' =>
  ⌜pc' = rb0.x30⌝ ∗
    sepExists fun rb' =>
      ⌜CalleeSavedPreservedFor AbiFlavor.sysv rb0 rb'⌝ ∗
        regsOwn rb' ∗
          StackBelow rb0.sp 0 ∗
            ⌜rb'.simd.v0 = BitVec.zeroExtend 128 (sumModel xs) ∧ rb'.fpsr = rb0.fpsr ||| sumFlags xs⌝ ∗
              ptsTo x dq (floatBytes xs)

theorem floatBytes_length (xs : List (BitVec 32)) : (floatBytes xs).length = 4 * xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [floatBytes, List.flatMap_cons, leBytes32] at ih ⊢; omega

theorem readSlice_floatBytes (xs : List (BitVec 32)) (i : Nat) (h : i < xs.length) :
    word32OfBytesLE (Pure.readSlice (floatBytes xs) (4 * i) 4) 0 = xs[i] := by
  induction xs generalizing i with
  | nil => simp at h
  | cons a xs ih =>
    have hl : (leBytes32 a).length = 4 := rfl
    have hfb : floatBytes (a :: xs) = leBytes32 a ++ floatBytes xs := rfl
    cases i with
    | zero =>
      rw [hfb, Pure.readSlice, Nat.mul_zero, List.drop_zero, List.take_left' hl]
      exact Pure.word32OfBytesLE_leBytes32 a
    | succ i =>
      rw [List.getElem_cons_succ, ← ih i (by simpa using h), hfb, Pure.readSlice, Pure.readSlice,
        show 4 * (i + 1) = 4 + 4 * i by omega, ← List.drop_drop, List.drop_left' hl]

theorem foldl_sumStep_fst (xs : List (BitVec 32)) (a f : BitVec 32) :
    (xs.foldl sumStep (a, f)).1 = xs.foldl (fun s x => (fpAdd fpFormat32 .RNE s x).1) a := by
  induction xs generalizing a f with
  | nil => rfl
  | cons y ys ih => exact ih _ _

theorem sumModel_take_succ (xs : List (BitVec 32)) (i : Nat) (h : i < xs.length) :
    sumModel (xs.take (i + 1)) = (fpAdd fpFormat32 .RNE (sumModel (xs.take i)) xs[i]).1 := by
  unfold sumModel
  rw [List.take_add_one, List.getElem?_eq_getElem h, Option.toList_some]
  exact List.foldl_append

theorem sumFlags_take_succ (xs : List (BitVec 32)) (i : Nat) (h : i < xs.length) :
    sumFlags (xs.take (i + 1)) =
      sumFlags (xs.take i) ||| (fpAdd fpFormat32 .RNE (sumModel (xs.take i)) xs[i]).2 := by
  have hfst := foldl_sumStep_fst (xs.take i) 0#32 0#32
  simp only [sumFlags, sumModel] at hfst ⊢
  rw [List.take_add_one, List.getElem?_eq_getElem h, Option.toList_some, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil, sumStep]
  rw [hfst]
  rfl

end FPLean.Spikes.Sum
