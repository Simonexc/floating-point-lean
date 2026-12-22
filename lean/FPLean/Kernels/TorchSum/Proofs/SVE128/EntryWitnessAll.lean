-- STATUS: EVIDENCE (not an approved statement)
import FPLean.Kernels.TorchSum.Proofs.SVE128.EntryWitness
import FPLean.Kernels.TorchSum.Proofs.RealisableV2

/-!
# The entry hypotheses of `VisT1V2_SVE128 pinnedCode` can be met for every input, `4 ≤ n ≤ 2^46 − 2^14`

`gState xs o` is `wState` (`EntryWitness.lean`) with the input moved to `0x10000`, just above the
stack, where it can grow to the end of the 48-bit address space, and with any input `xs` and any
initial output word `o`. `gState_hyps` proves every entry hypothesis there. So the headline theorem is
not vacuous in any of the code's regimes: main loop (`n ≥ 96`), full cascade blocks (`n ≥ 512`),
leftover rows, 2-vector tail and scalar tail (`n % 8 ≠ 0`). `Proofs/RealisableV2.lean` shows `n ≤ 2^46`
for every state that meets the hypotheses, so only the last `2^14` values of `n` are left undecided.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FPLean.Kernels.SVE128

open Arm64 Specs.Dsl FPLean.TorchSum

def gPtr : List (BitVec 8) := leBytes64 0x4000#64 ++ leBytes64 0x10000#64

/-- Code, pointer array, output word, stack, input; nothing else mapped. -/
def gMem (xs : List (BitVec 32)) (o : BitVec 32) : Memory :=
  ⟨fun a =>
    if (a - 0x1000#64).toNat < pinnedCode.length then
      some (some (Perm.rx, {}), pinnedCode.getD (a - 0x1000#64).toNat 0#8)
    else if (a - 0x2000#64).toNat < 16 then some (some (Perm.rw, {}), gPtr.getD (a - 0x2000#64).toNat 0#8)
    else if (a - 0x4000#64).toNat < 4 then
      some (some (Perm.rw, {}), (leBytes32 o).getD (a - 0x4000#64).toNat 0#8)
    else if (a - 0xff50#64).toNat < 176 then
      some (some (Perm.rw, {}), (List.replicate 176 0#8).getD (a - 0xff50#64).toNat 0#8)
    else if (a - 0x10000#64).toNat < 4 * xs.length then
      some (some (Perm.rw, {}), (V2.floatBytes xs).getD (a - 0x10000#64).toNat 0#8)
    else none⟩

def gState (xs : List (BitVec 32)) (o : BitVec 32) : State :=
  { regs := (((RegFile.empty.write 0#5 0x2000#64).write 3#5 (BitVec.ofNat 64 xs.length)).write 4#5 1#64).write
      30#5 0x5001#64
    sp := 0x10000#64
    pc := 0x1000#64
    mem := gMem xs o
    os := {} }

section
variable {xs : List (BitVec 32)} {o : BitVec 32}

theorem gMem_va (hn : xs.length ≤ 2 ^ 46 - 2 ^ 14) : UserVaMapped (gMem xs o) := by
  intro a hm
  show a.toNat < 2 ^ 48
  by_cases h1 : (a - 0x1000#64).toNat < pinnedCode.length
  · rw [wCode_len] at h1; bv_omega
  by_cases h2 : (a - 0x2000#64).toNat < 16
  · bv_omega
  by_cases h3 : (a - 0x4000#64).toNat < 4
  · bv_omega
  by_cases h4 : (a - 0xff50#64).toNat < 176
  · bv_omega
  by_cases h5 : (a - 0x10000#64).toNat < 4 * xs.length
  · bv_omega
  · simp only [gMem, Mem.perm, h1, h2, h3, h4, h5, ↓reduceIte] at hm
    simp at hm

theorem gMem_code : V2.VisCodeAt pinnedCode 0x1000#64 (gMem xs o) := by
  intro i hi
  have e : (0x1000#64 + BitVec.ofNat 64 i - 0x1000#64).toNat = i := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; rw [wCode_len] at hi; omega
  simp only [gMem, Mem.perm, Mem.isLazyFree, Mem.read8, e, hi, ↓reduceIte,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  simp

/-- `seg_matches` for any memory. -/
theorem seg_matches' {m : Memory} {c : BitVec 8 → HeapCell} (hc : c = .rw ∨ c = .ro) {base : BitVec 64}
    {bs : List (BitVec 8)}
    (hm : ∀ a : BitVec 64, (a - base).toNat < bs.length →
      m.cells a = some (some (Perm.rw, {}), bs.getD (a - base).toNat 0#8)) :
    ∀ a x, (segH c base bs).phys a = some x →
      match x with
      | .rw b => m.read8 a = b ∧ m.perm a = some Perm.rw ∧ m.metaReadable a = true
      | .ro b => m.read8 a = b ∧ (m.perm a).r = true ∧ m.metaReadable a = true
      | .protNone => m.perm a = some Perm.protNone ∧ m.metaReadable a = true
      | .lazy => m.perm a = some Perm.rw := by
  intro a x hx
  simp only [segH] at hx
  split at hx
  · rename_i h
    cases hx
    have := hm a h
    rcases hc with rfl | rfl <;>
      exact ⟨by simp only [Mem.read8, this], by simp only [Mem.perm, this] <;> rfl, by
        simp only [Mem.metaReadable, this]; rfl⟩
  · cases hx

theorem gState_pre (h4 : 4 ≤ xs.length) (hn : xs.length ≤ 2 ^ 46 - 2 ^ 14) : SepProp.Satisfies
    (SepProp.sepConj (V2.visPre V2.visStackSVE128 xs o (0x2000#64, 0x10000#64, 0x4000#64) (gState xs o)) emp)
    (gState xs o).mem := by
  have l1 : gPtr.length = 16 := by decide
  have l2 := length_floatBytes xs
  have l3 : (leBytes32 o).length = 4 := rfl
  have l4 : (List.replicate 176 0#8).length = 176 := List.length_replicate
  have g1 : NoGhost (segH .ro 0x2000#64 gPtr) := segH_ghost ..
  have g2 : NoGhost (segH .ro 0x10000#64 (V2.floatBytes xs)) := segH_ghost ..
  have g3 : NoGhost (segH .rw 0x4000#64 (leBytes32 o)) := segH_ghost ..
  have g4 : NoGhost hStk := segH_ghost ..
  have g0 : NoGhost Heap.empty := ⟨fun _ => rfl, fun _ _ => rfl⟩
  have g34 := noGhost_union g3 g4
  have g234 := noGhost_union g2 g34
  have g1234 := noGhost_union g1 g234
  have un : ∀ h : Heap, h.union Heap.empty = h := fun h => heap_ext
    (fun a => by simp only [Heap.union, Heap.empty]; split <;> simp_all)
    (fun a => by simp only [Heap.union, Heap.empty]; split <;> simp_all)
    (fun a k => by simp only [Heap.union, Heap.empty]; split <;> simp_all)
  refine ⟨_, ⟨_, Heap.empty, disjoint_of g1234 g0 fun _ => Or.inr rfl,
    (un _).symm, ⟨Heap.empty, _, disjoint_of g0 g1234 fun _ => Or.inl rfl, rfl, ⟨rfl, ?_⟩,
      ⟨_, _, disjoint_of g1 g234 ?_, rfl, segH_ro gPtr _ (by rw [l1]; decide),
        ⟨_, _, disjoint_of g2 g34 ?_, rfl, segH_ro _ _ (by rw [l2]; omega),
          ⟨_, hStk, disjoint_of g3 g4 ?_, rfl, segH_rw _ _ (by rw [l3]; decide), ?_⟩⟩⟩⟩, rfl⟩, ?_, ?_⟩
  · refine ⟨rfl, rfl, rfl, h4, ?_, ?_⟩
    · show xs.length < 2 ^ 61
      omega
    · show 0x10000 + 4 * xs.length ≤ 2 ^ 64
      omega
  · intro a
    by_cases h : (a - 0x2000#64).toNat < 16
    · right
      simp only [Heap.union, hStk, segH, l2, l3, l4]
      rw [if_neg (by bv_omega), if_neg (by bv_omega), if_neg (by bv_omega)]
    · left; simp only [segH, l1, h, ↓reduceIte]
  · intro a
    by_cases h : (a - 0x10000#64).toNat < 4 * xs.length
    · right
      simp only [Heap.union, hStk, segH, l3, l4]
      rw [if_neg (by bv_omega), if_neg (by bv_omega)]
    · left; simp only [segH, l2, h, ↓reduceIte]
  · intro a
    by_cases h : (a - 0x4000#64).toNat < 4
    · right; simp only [hStk, segH, l4]; rw [if_neg (by bv_omega)]
    · left; simp only [segH, l3, h, ↓reduceIte]
  · refine ⟨⟨fun _ => none⟩, heap_ext (fun a => ?_) (fun _ => rfl) (fun _ _ => rfl)⟩
    simp only [hStk, segH, l4, regionHeap, InRegion]
    show (if (a - 0xff50#64).toNat < 176 then _ else _) = if (a - (0x10000#64 - BitVec.ofNat 64 176)).toNat < 176 then _ else _
    rw [show (0x10000#64 - BitVec.ofNat 64 176 : BitVec 64) = 0xff50#64 by decide]
    by_cases h : (a - 0xff50#64).toNat < 176
    · rw [if_pos h, if_pos h, List.getD_eq_getElem?_getD, List.getElem?_replicate, if_pos h]; rfl
    · rw [if_neg h, if_neg h]
  · have c := wCode_len
    refine union_matches (seg_matches' (.inr rfl) fun a h => ?_) (union_matches (seg_matches' (.inr rfl) fun a h => ?_)
      (union_matches (seg_matches' (.inl rfl) fun a h => ?_) (seg_matches' (.inl rfl) fun a h => ?_)))
    · rw [l1] at h
      simp only [gState, gMem, c]
      rw [if_neg (by bv_omega), if_pos h]
    · rw [l2] at h
      simp only [gState, gMem, c]
      rw [if_neg (by bv_omega), if_neg (by bv_omega), if_neg (by bv_omega), if_neg (by bv_omega), if_pos h]
    · rw [l3] at h
      simp only [gState, gMem, c]
      rw [if_neg (by bv_omega), if_neg (by bv_omega), if_pos h]
    · rw [l4] at h
      simp only [gState, gMem, c]
      rw [if_neg (by bv_omega), if_neg (by bv_omega), if_neg (by bv_omega), if_pos h]
  · exact ⟨⟨0, fun g _ => ⟨g1234.1 g, g1234.2 g⟩⟩, fun g => ⟨0, fun k _ => g1234.2 g k⟩, fun g m _ _ h => by
      rw [g1234.1] at h; cases h⟩

end

/-- **Every entry hypothesis of `VisT1V2_SVE128 pinnedCode` holds at `gState xs o`**, for every input of
length `4 ≤ n ≤ 2^46 − 2^14` and every initial output word. -/
theorem gState_hyps (xs : List (BitVec 32)) (o : BitVec 32) (h4 : 4 ≤ xs.length)
    (hn : xs.length ≤ 2 ^ 46 - 2 ^ 14) :
    (0x1000#64 : BitVec 64).toNat % 4 = 0 ∧ (0x1000#64 : BitVec 64).toNat + pinnedCode.length ≤ 2 ^ 48 ∧
    AapcsEntry (gState xs o) 0x1000#64 ∧ WellFormedEntry (gState xs o) ∧ V2.VL128 (gState xs o) ∧
    V2.VisCodeAt pinnedCode 0x1000#64 (gState xs o).mem ∧
    SepProp.Satisfies (SepProp.sepConj ((V2.visSpec V2.visStackSVE128 xs o (visT1PostV2 xs o)).pre
      (0x2000#64, 0x10000#64, 0x4000#64) (gState xs o)) emp) (gState xs o).mem :=
  ⟨by decide, by rw [wCode_len]; decide,
    ⟨rfl, rfl, by show Arm64.CpuState.spAligned wState = true; decide⟩,
    ⟨gMem_va hn, ⟨by show (0#64 &&& ~~~(0#64) : BitVec 64) = 0#64; decide,
      by show (0#64 &&& ~~~SIGABRT_MASK : BitVec 64) = 0#64; decide⟩, ⟨rfl, rfl, rfl⟩⟩,
    rfl, gMem_code, gState_pre h4 hn⟩

end FPLean.Kernels.SVE128
