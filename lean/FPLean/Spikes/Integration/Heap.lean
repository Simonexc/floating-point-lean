-- STATUS: EVIDENCE (not an approved statement)
import FPLean.Spikes.Integration.Compose

/-!
# Integration skeleton: partial-heap lemmas for `Specs.Dsl` (untrusted, proved)

Generic facts about AlphaProof Code's byte heaps (`Specs.Dsl.Heap`) used by the judgment glue:
* cells of a union come from its parts; a part's cell is the union's cell when the parts are disjoint;
* `pointsToBytes`/`pointsToBytesRO` own exactly the cells `base + k ↦ bs[k]`, without ghosts;
* `Sim h h'`: `h'` is `h` with some read-write bytes given other values (same domain, same ghosts);
  disjointness is invariant under `Sim`, and a `pointsToBytes` heap can be rewritten to any
  same-length byte list by a `Sim` step (`ptb_replace`).
-/

set_option autoImplicit false

namespace FPLean.Spikes.Integration

open Arm64 Specs.Dsl

/-- The facts `Heap.Matches` asks of one cell. -/
def CellOK (m : Memory) (a : BitVec 64) : HeapCell → Prop
  | .rw b => m.read8 a = b ∧ m.perm a = some Perm.rw ∧ m.metaReadable a = true
  | .ro b => m.read8 a = b ∧ (m.perm a).r = true ∧ m.metaReadable a = true
  | .protNone => m.perm a = some Perm.protNone ∧ m.metaReadable a = true
  | .lazy => m.perm a = some Perm.rw

theorem cellOK_of_matches {h : Heap} {m : Memory} (hm : h.Matches m) {a : BitVec 64} {c : HeapCell}
    (hc : h.phys a = some c) : CellOK m a c := by
  have := hm.1 a c hc
  cases c <;> exact this

theorem matches_of_cells {h : Heap} {m : Memory} (hc : ∀ a c, h.phys a = some c → CellOK m a c)
    (hg : h.GhostValid) : h.Matches m :=
  ⟨fun a c h' => by have := hc a c h'; cases c <;> exact this, hg⟩

/-! ## Unions -/

theorem phys_union_left {h1 h2 : Heap} {a : BitVec 64} {c : HeapCell} (h : h1.phys a = some c) :
    (h1.union h2).phys a = some c := by
  simp only [Heap.union, h]

theorem phys_union_none {h1 h2 : Heap} {a : BitVec 64} (h : h1.phys a = none) :
    (h1.union h2).phys a = h2.phys a := by
  simp only [Heap.union, h]

theorem phys_union_right {h1 h2 : Heap} (hd : h1.Disjoint h2) {a : BitVec 64} {c : HeapCell}
    (h : h2.phys a = some c) : (h1.union h2).phys a = some c := by
  rcases hd.1 a with h1n | h2n | ⟨b, hb1, hb2⟩
  · rw [phys_union_none h1n, h]
  · rw [h] at h2n; cases h2n
  · rw [phys_union_left hb1, ← hb2]; exact h

theorem phys_union_some {h1 h2 : Heap} {a : BitVec 64} {c : HeapCell}
    (h : (h1.union h2).phys a = some c) : h1.phys a = some c ∨ h2.phys a = some c := by
  cases h1p : h1.phys a with
  | some c' => exact Or.inl (by rw [phys_union_left h1p] at h; exact h)
  | none => exact Or.inr (by rw [phys_union_none h1p] at h; exact h)

/-- A read-write cell of `h2` excludes any cell of a disjoint `h1`. -/
theorem disj_rw_right {h1 h2 : Heap} (hd : h1.Disjoint h2) {a : BitVec 64} {b : BitVec 8}
    (h : h2.phys a = some (.rw b)) : h1.phys a = none := by
  rcases hd.1 a with h1n | h2n | ⟨_, _, hb2⟩
  · exact h1n
  · rw [h] at h2n; cases h2n
  · rw [h] at hb2; cases hb2

theorem disj_rw_left {h1 h2 : Heap} (hd : h1.Disjoint h2) {a : BitVec 64} {b : BitVec 8}
    (h : h1.phys a = some (.rw b)) : h2.phys a = none := by
  rcases hd.1 a with h1n | h2n | ⟨_, hb1, _⟩
  · rw [h] at h1n; cases h1n
  · exact h2n
  · rw [h] at hb1; cases hb1

/-! ## Byte points-to heaps -/

theorem add_one_ofNat (a : BitVec 64) (k : Nat) :
    a + 1#64 + BitVec.ofNat 64 k = a + BitVec.ofNat 64 (k + 1) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem ptb_at : ∀ (bs : List (BitVec 8)) (a : BitVec 64) (h : Heap), (pointsToBytes a bs).holds h →
    ∀ k, k < bs.length → h.phys (a + BitVec.ofNat 64 k) = some (.rw (bs.getD k 0#8))
  | [], _, _, _, k, hk => absurd hk (Nat.not_lt_zero _)
  | b :: bs, a, _, ⟨h1, h2, hd, hu, hb, hrest⟩, k, hk => by
    subst hu
    have hb' : h1 = Heap.singleton a b := hb
    cases k with
    | zero =>
      apply phys_union_left
      subst hb'
      simp [Heap.singleton]
    | succ k =>
      have := ptb_at bs (a + 1#64) h2 hrest k (by simpa using hk)
      rw [add_one_ofNat] at this
      exact phys_union_right hd (by simpa using this)

theorem ptbRO_at : ∀ (bs : List (BitVec 8)) (a : BitVec 64) (h : Heap), (pointsToBytesRO a bs).holds h →
    ∀ k, k < bs.length → h.phys (a + BitVec.ofNat 64 k) = some (.ro (bs.getD k 0#8))
  | [], _, _, _, k, hk => absurd hk (Nat.not_lt_zero _)
  | b :: bs, a, _, ⟨h1, h2, hd, hu, hb, hrest⟩, k, hk => by
    subst hu
    have hb' : h1 = Heap.singletonRO a b := hb
    cases k with
    | zero =>
      apply phys_union_left
      subst hb'
      simp [Heap.singletonRO]
    | succ k =>
      have := ptbRO_at bs (a + 1#64) h2 hrest k (by simpa using hk)
      rw [add_one_ofNat] at this
      exact phys_union_right hd (by simpa using this)

theorem ptb_cells : ∀ (bs : List (BitVec 8)) (a : BitVec 64) (h : Heap), (pointsToBytes a bs).holds h →
    ∀ x c, h.phys x = some c → ∃ k, k < bs.length ∧ x = a + BitVec.ofNat 64 k ∧ c = .rw (bs.getD k 0#8)
  | [], _, _, he, x, c, hc => by
    have he' : _ = Heap.empty := he
    subst he'; cases hc
  | b :: bs, a, _, ⟨h1, h2, _, hu, hb, hrest⟩, x, c, hc => by
    subst hu
    have hb' : h1 = Heap.singleton a b := hb
    subst hb'
    rcases phys_union_some hc with h1c | h2c
    · simp only [Heap.singleton] at h1c
      split at h1c
      · rename_i hx
        cases h1c
        exact ⟨0, by simp, by simpa using hx, rfl⟩
      · cases h1c
    · obtain ⟨k, hk, hx, hc'⟩ := ptb_cells bs (a + 1#64) h2 hrest x c h2c
      exact ⟨k + 1, by simpa using hk, by rw [hx, add_one_ofNat], by simpa using hc'⟩

theorem ptbRO_cells : ∀ (bs : List (BitVec 8)) (a : BitVec 64) (h : Heap), (pointsToBytesRO a bs).holds h →
    ∀ x c, h.phys x = some c → ∃ k, k < bs.length ∧ x = a + BitVec.ofNat 64 k ∧ c = .ro (bs.getD k 0#8)
  | [], _, _, he, x, c, hc => by
    have he' : _ = Heap.empty := he
    subst he'; cases hc
  | b :: bs, a, _, ⟨h1, h2, _, hu, hb, hrest⟩, x, c, hc => by
    subst hu
    have hb' : h1 = Heap.singletonRO a b := hb
    subst hb'
    rcases phys_union_some hc with h1c | h2c
    · simp only [Heap.singletonRO] at h1c
      split at h1c
      · rename_i hx
        cases h1c
        exact ⟨0, by simp, by simpa using hx, rfl⟩
      · cases h1c
    · obtain ⟨k, hk, hx, hc'⟩ := ptbRO_cells bs (a + 1#64) h2 hrest x c h2c
      exact ⟨k + 1, by simpa using hk, by rw [hx, add_one_ofNat], by simpa using hc'⟩

/-! ## Same heap, other read-write values -/

/-- `h'` is `h` with some read-write bytes given other values. -/
def Sim (h h' : Heap) : Prop :=
  (∀ a, h'.phys a = h.phys a ∨ ∃ b b', h.phys a = some (.rw b) ∧ h'.phys a = some (.rw b')) ∧
    h'.auth = h.auth ∧ h'.frag = h.frag

theorem sim_refl (h : Heap) : Sim h h := ⟨fun _ => Or.inl rfl, rfl, rfl⟩

theorem sim_union {h1 h1' h2 h2' : Heap} (s1 : Sim h1 h1') (s2 : Sim h2 h2') :
    Sim (h1.union h2) (h1'.union h2') := by
  refine ⟨fun a => ?_, ?_, ?_⟩
  · cases hp : h1.phys a with
    | some c =>
      rcases s1.1 a with e | ⟨b, b', hb, hb'⟩
      · rw [hp] at e
        exact Or.inl (by rw [phys_union_left e, phys_union_left hp])
      · exact Or.inr ⟨b, b', phys_union_left hb, phys_union_left hb'⟩
    | none =>
      have hp' : h1'.phys a = none := by
        rcases s1.1 a with e | ⟨b, b', hb, _⟩
        · rw [e, hp]
        · rw [hp] at hb; cases hb
      rw [phys_union_none hp, phys_union_none hp']
      exact s2.1 a
  · simp only [Heap.union, s1.2.1, s2.2.1]
  · simp only [Heap.union, s1.2.2, s2.2.2]

theorem disj_sim_right {g h h' : Heap} (hd : g.Disjoint h) (s : Sim h h') : g.Disjoint h' := by
  obtain ⟨hp, ha, hf, hc⟩ := hd
  refine ⟨fun a => ?_, ?_, ?_, ?_⟩
  · rcases s.1 a with e | ⟨b, b', hb, hb'⟩
    · rw [e]; exact hp a
    · rcases hp a with g0 | h0 | ⟨_, _, hr⟩
      · exact Or.inl g0
      · rw [hb] at h0; cases h0
      · rw [hb] at hr; cases hr
  · rw [s.2.1]; exact ha
  · rw [s.2.2]; exact hf
  · rw [s.2.1, s.2.2]; exact hc

theorem disj_sim_left {g h h' : Heap} (hd : h.Disjoint g) (s : Sim h h') : h'.Disjoint g := by
  obtain ⟨hp, ha, hf, hc⟩ := hd
  refine ⟨fun a => ?_, ?_, ?_, ?_⟩
  · rcases s.1 a with e | ⟨b, b', hb, hb'⟩
    · rw [e]; exact hp a
    · rcases hp a with h0 | g0 | ⟨_, hr, _⟩
      · rw [hb] at h0; cases h0
      · exact Or.inr (Or.inl g0)
      · rw [hb] at hr; cases hr
  · rw [s.2.1]; exact ha
  · rw [s.2.2]; exact hf
  · rw [s.2.1, s.2.2]; exact hc

theorem sim_singleton (a : BitVec 64) (b b' : BitVec 8) : Sim (Heap.singleton a b) (Heap.singleton a b') := by
  refine ⟨fun x => ?_, rfl, rfl⟩
  by_cases hx : x = a
  · exact Or.inr ⟨b, b', by simp [Heap.singleton, hx], by simp [Heap.singleton, hx]⟩
  · exact Or.inl (by simp [Heap.singleton, hx])

theorem ptb_replace : ∀ (bs bs' : List (BitVec 8)) (a : BitVec 64) (h : Heap),
    bs.length = bs'.length → (pointsToBytes a bs).holds h →
    ∃ h', (pointsToBytes a bs').holds h' ∧ Sim h h'
  | [], [], _, h, _, he => ⟨h, he, sim_refl h⟩
  | [], _ :: _, _, _, hl, _ => by simp at hl
  | _ :: _, [], _, _, hl, _ => by simp at hl
  | b :: bs, b' :: bs', a, _, hl, ⟨h1, h2, hd, hu, hb, hrest⟩ => by
    subst hu
    have hb1 : h1 = Heap.singleton a b := hb
    subst hb1
    obtain ⟨h2', hh2', s2⟩ := ptb_replace bs bs' (a + 1#64) h2 (by simpa using hl) hrest
    have s1 := sim_singleton a b b'
    exact ⟨(Heap.singleton a b').union h2',
      ⟨_, _, disj_sim_right (disj_sim_left hd s1) s2, rfl, rfl, hh2'⟩, sim_union s1 s2⟩

theorem sim_region (base : BitVec 64) (len : Nat) (m1 m2 : Mem Unit) :
    Sim (regionHeap base len m1) (regionHeap base len m2) := by
  refine ⟨fun x => ?_, rfl, rfl⟩
  by_cases hx : InRegion base len x
  · exact Or.inr ⟨m1.read8 x, m2.read8 x, by simp [regionHeap, hx], by simp [regionHeap, hx]⟩
  · exact Or.inl (by simp [regionHeap, hx])

theorem ghostValid_of_sim {h h' : Heap} (s : Sim h h') (hg : h.GhostValid) : h'.GhostValid := by
  unfold Heap.GhostValid at *
  rw [s.2.1, s.2.2]; exact hg

end FPLean.Spikes.Integration
