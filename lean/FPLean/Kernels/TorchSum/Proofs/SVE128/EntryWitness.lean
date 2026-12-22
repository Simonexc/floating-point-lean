-- STATUS: EVIDENCE (not an approved statement)
import FPLean.Kernels.TorchSum.Proofs.SVE128.PinnedCode
import FPLean.Kernels.TorchSum.T1V2
import FPLean.Skeleton.ConcreteRun

/-!
# The entry hypotheses of `VisT1V2_SVE128 pinnedCode` can be met (`n = 4`)

A concrete state `wState`: `pinnedCode` at `0x1000` (`r-x`), the pointer array `[outP, inP]` at
`0x2000`, four input words `+0` at `0x3000`, the output word at `0x4000`, 176 bytes of stack below
`sp = 0x10000`; `x0 = 0x2000`, `x3 = 4`, `x4 = 1`, `VL = 128`. `wState_hyps` proves every hypothesis
that `subroutineOkExt` and `VisT1V2With` put on the entry state, so the headline theorem is not
vacuous. (`Proofs/RealisableV2.lean` gives the other side: which `n` cannot be met.)
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FPLean.Kernels.SVE128

open Arm64 Specs.Dsl FPLean.TorchSum

/-! ## Heaps of one segment -/

/-- The heap owning exactly `bs` at `base`, each cell built by `c` (`.rw` or `.ro`). -/
def segH (c : BitVec 8 → HeapCell) (base : BitVec 64) (bs : List (BitVec 8)) : Heap where
  phys := fun a => if (a - base).toNat < bs.length then some (c (bs.getD (a - base).toNat 0#8)) else none

theorem heap_ext {h1 h2 : Heap} (hp : ∀ a, h1.phys a = h2.phys a) (ha : ∀ g, h1.auth g = h2.auth g)
    (hf : ∀ g k, h1.frag g k = h2.frag g k) : h1 = h2 := by
  cases h1; cases h2
  simp only [Heap.mk.injEq]
  exact ⟨funext hp, funext ha, funext fun g => funext (hf g)⟩

/-- No ghost entries. -/
def NoGhost (h : Heap) : Prop := (∀ g, h.auth g = none) ∧ ∀ g k, h.frag g k = none

theorem noGhost_union {h1 h2 : Heap} (g1 : NoGhost h1) (g2 : NoGhost h2) : NoGhost (h1.union h2) :=
  ⟨fun g => by simp [Heap.union, g1.1, g2.1], fun g k => by simp [Heap.union, g1.2, g2.2]⟩

theorem disjoint_of {h1 h2 : Heap} (g1 : NoGhost h1) (g2 : NoGhost h2)
    (hp : ∀ a, h1.phys a = none ∨ h2.phys a = none) : h1.Disjoint h2 :=
  ⟨fun a => (hp a).elim Or.inl fun h => Or.inr (Or.inl h), fun g => Or.inl (g1.1 g),
    fun g k => Or.inl (g1.2 g k), fun g m k v h => by
      rcases h with ⟨h, _⟩ | ⟨h, _⟩
      · rw [g1.1] at h; cases h
      · rw [g2.1] at h; cases h⟩

theorem segH_ghost (c : BitVec 8 → HeapCell) (base : BitVec 64) (bs : List (BitVec 8)) : NoGhost (segH c base bs) :=
  ⟨fun _ => rfl, fun _ _ => rfl⟩

/-- One byte split off the front of a segment. -/
theorem segH_cons (c : BitVec 8 → HeapCell) (base : BitVec 64) (b : BitVec 8) (bs : List (BitVec 8))
    (hl : bs.length + 1 < 2 ^ 64) :
    (segH c base [b]).Disjoint (segH c (base + 1#64) bs) ∧
      segH c base (b :: bs) = (segH c base [b]).union (segH c (base + 1#64) bs) := by
  have key : ∀ a : BitVec 64, (a - base).toNat ≠ 0 → (a - (base + 1#64)).toNat = (a - base).toNat - 1 := by
    intro a h; bv_omega
  have key0 : ∀ a : BitVec 64, (a - base).toNat = 0 → (a - (base + 1#64)).toNat = 2 ^ 64 - 1 := by
    intro a h; bv_omega
  constructor
  · refine disjoint_of (segH_ghost ..) (segH_ghost ..) fun a => ?_
    by_cases h : (a - base).toNat = 0
    · right; simp only [segH, key0 a h]; rw [if_neg (by omega)]
    · left; simp only [segH, List.length_singleton]; rw [if_neg (by omega)]
  · refine heap_ext (fun a => ?_) (fun _ => rfl) (fun _ _ => rfl)
    by_cases h : (a - base).toNat = 0
    · simp only [segH, Heap.union, h, List.length_cons, List.length_nil]
      rw [if_pos (by omega), if_pos (by omega)]; rfl
    · simp only [segH, Heap.union, key a h, List.length_cons, List.length_nil]
      rw [if_neg (show ¬ (a - base).toNat < 0 + 1 by omega)]
      by_cases h2 : (a - base).toNat < bs.length + 1
      · rw [if_pos h2, if_pos (by omega)]
        obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h
        rw [hj]; simp
      · rw [if_neg h2, if_neg (by omega)]

theorem segH_nil (c : BitVec 8 → HeapCell) (base : BitVec 64) : segH c base [] = Heap.empty :=
  heap_ext (fun _ => by simp [segH, Heap.empty]) (fun _ => rfl) (fun _ _ => rfl)

theorem segH_one (c : BitVec 8 → HeapCell) (base : BitVec 64) (b : BitVec 8) (a : BitVec 64) :
    (segH c base [b]).phys a = if a == base then some (c b) else none := by
  by_cases h : a = base
  · subst h
    have h0 : (a - a).toNat = 0 := by rw [BitVec.sub_self]; rfl
    simp only [segH, h0, List.length_singleton, beq_self_eq_true, ↓reduceIte, Nat.zero_lt_one]; rfl
  · have h1 : ¬ (a - base).toNat < 1 := fun h' => h (by bv_omega)
    simp only [segH, List.length_singleton, h1, ↓reduceIte, beq_iff_eq, h]

theorem segH_rw : ∀ (bs : List (BitVec 8)) (base : BitVec 64), bs.length < 2 ^ 64 →
    (pointsToBytes base bs).holds (segH .rw base bs)
  | [], base, _ => segH_nil _ base
  | b :: bs, base, hl => by
    have h := segH_cons .rw base b bs hl
    exact ⟨_, _, h.1, h.2, heap_ext (segH_one _ _ _) (fun _ => rfl) (fun _ _ => rfl),
      segH_rw bs (base + 1#64) (Nat.lt_of_succ_lt hl)⟩

theorem segH_ro : ∀ (bs : List (BitVec 8)) (base : BitVec 64), bs.length < 2 ^ 64 →
    (pointsToBytesRO base bs).holds (segH .ro base bs)
  | [], base, _ => segH_nil _ base
  | b :: bs, base, hl => by
    have h := segH_cons .ro base b bs hl
    exact ⟨_, _, h.1, h.2, heap_ext (segH_one _ _ _) (fun _ => rfl) (fun _ _ => rfl),
      segH_ro bs (base + 1#64) (Nat.lt_of_succ_lt hl)⟩

/-! ## The state -/

def wXs : List (BitVec 32) := [0#32, 0#32, 0#32, 0#32]
def wPtr : List (BitVec 8) := leBytes64 0x4000#64 ++ leBytes64 0x3000#64

/-- Code, pointer array, input, output word, stack; nothing else mapped. -/
def wMem : Memory :=
  ⟨fun a =>
    if (a - 0x1000#64).toNat < pinnedCode.length then
      some (some (Perm.rx, {}), pinnedCode.getD (a - 0x1000#64).toNat 0#8)
    else if (a - 0x2000#64).toNat < 16 then some (some (Perm.rw, {}), wPtr.getD (a - 0x2000#64).toNat 0#8)
    else if (a - 0x3000#64).toNat < 16 then
      some (some (Perm.rw, {}), (V2.floatBytes wXs).getD (a - 0x3000#64).toNat 0#8)
    else if (a - 0x4000#64).toNat < 4 then
      some (some (Perm.rw, {}), (leBytes32 0#32).getD (a - 0x4000#64).toNat 0#8)
    else if (a - 0xff50#64).toNat < 176 then
      some (some (Perm.rw, {}), (List.replicate 176 0#8).getD (a - 0xff50#64).toNat 0#8)
    else none⟩

def wState : State :=
  { regs := (((RegFile.empty.write 0#5 0x2000#64).write 3#5 4#64).write 4#5 1#64).write 30#5 0x5001#64
    sp := 0x10000#64
    pc := 0x1000#64
    mem := wMem
    os := {} }

theorem wCode_len : pinnedCode.length = 1476 := by decide +kernel

theorem wMem_va : UserVaMapped wMem := by
  intro a hm
  show a.toNat < 2 ^ 48
  by_cases h1 : (a - 0x1000#64).toNat < pinnedCode.length
  · rw [wCode_len] at h1; bv_omega
  by_cases h2 : (a - 0x2000#64).toNat < 16
  · bv_omega
  by_cases h3 : (a - 0x3000#64).toNat < 16
  · bv_omega
  by_cases h4 : (a - 0x4000#64).toNat < 4
  · bv_omega
  by_cases h5 : (a - 0xff50#64).toNat < 176
  · bv_omega
  · simp only [wMem, Mem.perm, h1, h2, h3, h4, h5, ↓reduceIte] at hm
    simp at hm

theorem wMem_code : V2.VisCodeAt pinnedCode 0x1000#64 wMem := by
  intro i hi
  have e : (0x1000#64 + BitVec.ofNat 64 i - 0x1000#64).toNat = i := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; rw [wCode_len] at hi; omega
  simp only [wMem, Mem.perm, Mem.isLazyFree, Mem.read8, e, hi, ↓reduceIte,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  simp

/-- A segment of `wMem` read as a heap matches it. -/
theorem seg_matches {c : BitVec 8 → HeapCell} (hc : c = .rw ∨ c = .ro) {base : BitVec 64}
    {bs : List (BitVec 8)}
    (hm : ∀ a : BitVec 64, (a - base).toNat < bs.length →
      wMem.cells a = some (some (Perm.rw, {}), bs.getD (a - base).toNat 0#8)) :
    ∀ a x, (segH c base bs).phys a = some x →
      match x with
      | .rw b => wMem.read8 a = b ∧ wMem.perm a = some Perm.rw ∧ wMem.metaReadable a = true
      | .ro b => wMem.read8 a = b ∧ (wMem.perm a).r = true ∧ wMem.metaReadable a = true
      | .protNone => wMem.perm a = some Perm.protNone ∧ wMem.metaReadable a = true
      | .lazy => wMem.perm a = some Perm.rw := by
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

theorem union_matches {h1 h2 : Heap} {P : BitVec 64 → HeapCell → Prop}
    (m1 : ∀ a x, h1.phys a = some x → P a x) (m2 : ∀ a x, h2.phys a = some x → P a x) :
    ∀ a x, (h1.union h2).phys a = some x → P a x := by
  intro a x hx
  simp only [Heap.union] at hx
  split at hx
  · rename_i b hb; cases hx; exact m1 a _ hb
  · exact m2 a _ hx

def hPtr : Heap := segH .ro 0x2000#64 wPtr
def hIn : Heap := segH .ro 0x3000#64 (V2.floatBytes wXs)
def hOut : Heap := segH .rw 0x4000#64 (leBytes32 0#32)
def hStk : Heap := segH .rw 0xff50#64 (List.replicate 176 0#8)

theorem lens : wPtr.length = 16 ∧ (V2.floatBytes wXs).length = 16 ∧ (leBytes32 0#32).length = 4 ∧
    (List.replicate 176 0#8).length = 176 := by decide

theorem wState_pre : SepProp.Satisfies
    (SepProp.sepConj (V2.visPre V2.visStackSVE128 wXs 0#32 (0x2000#64, 0x3000#64, 0x4000#64) wState) emp)
    wState.mem := by
  obtain ⟨l1, l2, l3, l4⟩ := lens
  have g1 : NoGhost hPtr := segH_ghost ..
  have g2 : NoGhost hIn := segH_ghost ..
  have g3 : NoGhost hOut := segH_ghost ..
  have g4 : NoGhost hStk := segH_ghost ..
  have g0 : NoGhost Heap.empty := ⟨fun _ => rfl, fun _ _ => rfl⟩
  have g34 := noGhost_union g3 g4
  have g234 := noGhost_union g2 g34
  have g1234 := noGhost_union g1 g234
  have un : ∀ h : Heap, h.union Heap.empty = h := fun h => heap_ext
    (fun a => by simp only [Heap.union, Heap.empty]; split <;> simp_all)
    (fun a => by simp only [Heap.union, Heap.empty]; split <;> simp_all)
    (fun a k => by simp only [Heap.union, Heap.empty]; split <;> simp_all)
  refine ⟨hPtr.union (hIn.union (hOut.union hStk)), ⟨_, Heap.empty, disjoint_of g1234 g0 fun _ => Or.inr rfl,
    (un _).symm, ⟨Heap.empty, _, disjoint_of g0 g1234 fun _ => Or.inl rfl, rfl, ⟨rfl, ?_⟩,
      ⟨hPtr, _, disjoint_of g1 g234 ?_, rfl, segH_ro wPtr _ (by rw [l1]; decide),
        ⟨hIn, _, disjoint_of g2 g34 ?_, rfl, segH_ro _ _ (by rw [l2]; decide),
          ⟨hOut, hStk, disjoint_of g3 g4 ?_, rfl, segH_rw _ _ (by rw [l3]; decide), ?_⟩⟩⟩⟩, rfl⟩, ?_, ?_⟩
  · exact ⟨rfl, rfl, rfl, by decide, by decide, by decide⟩
  · intro a
    by_cases h : (a - 0x2000#64).toNat < 16
    · right
      simp only [Heap.union, hIn, hOut, hStk, segH, l2, l3, l4]
      rw [if_neg (by bv_omega), if_neg (by bv_omega), if_neg (by bv_omega)]
    · left; simp only [hPtr, segH, l1, h, ↓reduceIte]
  · intro a
    by_cases h : (a - 0x3000#64).toNat < 16
    · right
      simp only [Heap.union, hOut, hStk, segH, l3, l4]
      rw [if_neg (by bv_omega), if_neg (by bv_omega)]
    · left; simp only [hIn, segH, l2, h, ↓reduceIte]
  · intro a
    by_cases h : (a - 0x4000#64).toNat < 4
    · right; simp only [hStk, segH, l4]; rw [if_neg (by bv_omega)]
    · left; simp only [hOut, segH, l3, h, ↓reduceIte]
  · refine ⟨⟨fun _ => none⟩, heap_ext (fun a => ?_) (fun _ => rfl) (fun _ _ => rfl)⟩
    simp only [hStk, segH, l4, regionHeap, InRegion]
    show (if (a - 0xff50#64).toNat < 176 then _ else _) = if (a - (0x10000#64 - BitVec.ofNat 64 176)).toNat < 176 then _ else _
    rw [show (0x10000#64 - BitVec.ofNat 64 176 : BitVec 64) = 0xff50#64 by decide]
    by_cases h : (a - 0xff50#64).toNat < 176
    · rw [if_pos h, if_pos h, List.getD_eq_getElem?_getD, List.getElem?_replicate, if_pos h]; rfl
    · rw [if_neg h, if_neg h]
  · have c := wCode_len
    refine union_matches (seg_matches (.inr rfl) fun a h => ?_) (union_matches (seg_matches (.inr rfl) fun a h => ?_)
      (union_matches (seg_matches (.inl rfl) fun a h => ?_) (seg_matches (.inl rfl) fun a h => ?_)))
    · rw [l1] at h
      simp only [wMem, c]
      rw [if_neg (by bv_omega), if_pos h]
    · rw [l2] at h
      simp only [wMem, c]
      rw [if_neg (by bv_omega), if_neg (by bv_omega), if_pos h]
    · rw [l3] at h
      simp only [wMem, c]
      rw [if_neg (by bv_omega), if_neg (by bv_omega), if_neg (by bv_omega), if_pos h]
    · rw [l4] at h
      simp only [wMem, c]
      rw [if_neg (by bv_omega), if_neg (by bv_omega), if_neg (by bv_omega), if_neg (by bv_omega), if_pos h]
  · exact ⟨⟨0, fun g _ => ⟨g1234.1 g, g1234.2 g⟩⟩, fun g => ⟨0, fun k _ => g1234.2 g k⟩, fun g m _ _ h => by
      rw [g1234.1] at h; cases h⟩

/-- **Every entry hypothesis of `VisT1V2_SVE128 pinnedCode` holds at `wState`** (`n = 4`, `*out = +0`). -/
theorem wState_hyps :
    (0x1000#64 : BitVec 64).toNat % 4 = 0 ∧ (0x1000#64 : BitVec 64).toNat + pinnedCode.length ≤ 2 ^ 48 ∧
    wXs.length = 4 ∧ AapcsEntry wState 0x1000#64 ∧ WellFormedEntry wState ∧ V2.VL128 wState ∧
    V2.VisCodeAt pinnedCode 0x1000#64 wState.mem ∧
    SepProp.Satisfies (SepProp.sepConj ((V2.visSpec V2.visStackSVE128 wXs 0#32 (visT1PostV2 wXs 0#32)).pre
      (0x2000#64, 0x3000#64, 0x4000#64) wState) emp) wState.mem :=
  ⟨by decide, by rw [wCode_len]; decide, rfl, ⟨rfl, rfl, by decide⟩,
    ⟨wMem_va, ⟨by decide, by decide⟩, ⟨rfl, rfl, rfl⟩⟩, rfl, wMem_code, wState_pre⟩

end FPLean.Kernels.SVE128
