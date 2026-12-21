import FPLean.Kernels.TorchSum.Proofs.BinaryV2

/-!
# Realisable domain of the binary contract v2 (Astra S2)

`V2.visPre` states `4 ≤ n < 2^61` and `in + 4n ≤ 2^64`. Under the judgment's `WellFormedEntry`
(AlphaProof Code's `UserVaMapped`: every mapped byte lies below `2^48`), a satisfiable precondition
has the whole input range below `2^48`: `in + 4n ≤ 2^48`, hence `n ≤ 2^46`
(`visPre_input_below_2pow48`, `visPre_n_le_2pow46`; `n < 2^46` once the disjoint output word is also
counted, not formalised). For larger `n` the binary statements (`V2.VisContractWith`, `VisT1V2With`)
hold vacuously; the effective domain is `4 ≤ n < 2^46`.
-/

set_option autoImplicit false

namespace FPLean.TorchSum

open Arm64 Specs.Dsl

theorem union_phys_isSome_left {h1 h2 : Heap} {a : BitVec 64} (h : (h1.phys a).isSome) :
    ((h1.union h2).phys a).isSome := by
  simp only [Heap.union]; split <;> simp_all

theorem union_phys_isSome_right {h1 h2 : Heap} {a : BitVec 64} (h : (h2.phys a).isSome) :
    ((h1.union h2).phys a).isSome := by
  simp only [Heap.union]; split <;> simp_all

theorem add_one_add_ofNat (base : BitVec 64) (k : ℕ) :
    base + 1#64 + BitVec.ofNat 64 k = base + BitVec.ofNat 64 (k + 1) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- Every byte of a read-only byte list is in the heap's domain. -/
theorem pointsToBytesRO_isSome :
    ∀ (bs : List (BitVec 8)) (base : BitVec 64) (h : Heap), (pointsToBytesRO base bs).holds h →
      ∀ k < bs.length, (h.phys (base + BitVec.ofNat 64 k)).isSome
  | [], _, _, _, k, hk => absurd hk (Nat.not_lt_zero _)
  | b :: bs, base, h, ⟨h1, h2, _, hu, hb, hrest⟩, k, hk => by
    subst hu
    cases k with
    | zero =>
      apply union_phys_isSome_left
      have hb' : h1 = Heap.singletonRO base b := hb
      subst hb'
      simp [Heap.singletonRO]
    | succ k =>
      apply union_phys_isSome_right
      have := pointsToBytesRO_isSome bs (base + 1#64) h2 hrest k (by simpa using hk)
      rwa [add_one_add_ofNat] at this

theorem mapped_of_matches {h : Heap} {m : Memory} (hm : h.Matches m) {a : BitVec 64}
    (ha : (h.phys a).isSome) : (m.perm a).mapped = true := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp ha
  have := hm.1 a c hc
  cases c with
  | rw b => simp [this.2.1]
  | ro b =>
    have hr := this.2.1
    cases hp : m.perm a with
    | none => rw [hp] at hr; simp at hr
    | some p => simp
  | protNone => simp [this.1]
  | lazy => simp [this]

theorem length_floatBytes (xs : List (BitVec 32)) : (V2.floatBytes xs).length = 4 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [V2.floatBytes, List.flatMap_cons, List.length_append] at ih ⊢
    rw [ih]; simp [AsmCore.leBytes32]; ring

/-- **A satisfiable v2 precondition puts the input below `2^48`.** -/
theorem visPre_input_below_2pow48 {sn : ℕ} {xs : List (BitVec 32)} {o : BitVec 32}
    {a : BitVec 64 × BitVec 64 × BitVec 64} {s0 : State} {R : SepProp} {m : Memory}
    (hwf : UserVaMapped m) (hS : SepProp.Satisfies (SepProp.sepConj (V2.visPre sn xs o a s0) R) m) :
    a.2.1.toNat + 4 * xs.length ≤ 2 ^ 48 := by
  obtain ⟨H, ⟨hP, hR, _, hu, ⟨h0, hr0, _, hu0, ⟨_, hpure⟩, ⟨hptr, hr1, _, hu1, _,
    ⟨hin, hr2, _, hu2, hinp, _⟩⟩⟩, _⟩, hm⟩ := hS
  have hn : 4 ≤ xs.length := hpure.2.2.2.1
  have hwrap : a.2.1.toNat + 4 * xs.length ≤ 2 ^ 64 := hpure.2.2.2.2.2
  have hk : 4 * xs.length - 1 < (V2.floatBytes xs).length := by rw [length_floatBytes]; omega
  have hs := pointsToBytesRO_isSome _ _ _ hinp _ hk
  subst hu hu0 hu1 hu2
  have hH := union_phys_isSome_left (h2 := hR)
    (union_phys_isSome_right (h1 := h0) (union_phys_isSome_right (h1 := hptr)
      (union_phys_isSome_left (h2 := hr2) hs)))
  have hlt := hwf _ (mapped_of_matches hm hH)
  simp only [USER_VA_LIMIT, BitVec.toNat_add, BitVec.toNat_ofNat] at hlt
  have : (4 * xs.length - 1) % 2 ^ 64 = 4 * xs.length - 1 := Nat.mod_eq_of_lt (by omega)
  rw [this, Nat.mod_eq_of_lt (by omega)] at hlt
  omega

/-- **Effective domain**: a satisfiable v2 precondition (under `WellFormedEntry`) has `n ≤ 2^46`.
(Strictly less once the disjoint, also mapped, output word is counted; not formalised.) -/
theorem visPre_n_le_2pow46 {sn : ℕ} {xs : List (BitVec 32)} {o : BitVec 32}
    {a : BitVec 64 × BitVec 64 × BitVec 64} {s0 : State} {R : SepProp}
    (hwf : WellFormedEntry s0) (hS : SepProp.Satisfies (SepProp.sepConj (V2.visPre sn xs o a s0) R) s0.mem) :
    xs.length ≤ 2 ^ 46 := by
  have := visPre_input_below_2pow48 hwf.1 hS
  omega

end FPLean.TorchSum
