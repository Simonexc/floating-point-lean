-- STATUS: EVIDENCE (not an approved statement)
import FPLean.Spikes.Body.Loop

/-!
# Spike A: the body block in ProofLib's vocabulary, both sides (untrusted, proved)

* `read128_eq`, `canRead_16`: a 16-byte `q` load is four 4-byte words (pure memory lemmas).
* `rowData_of_bytes`: the loop's data hypothesis (rows `r .. r + m - 1` readable, with the input
  values) from a byte-level description of the array, as ProofLib's points-to soundness lemmas give
  it (`GroundHoldsAt.ptsTo_discarded_sound`); `rowData_of_ptsTo` from the resource itself.
* `loopRegs`, `ofState_loopPost`: ProofLib's register view at the loop exit.
* `loop_then_segment` (out of the loop, back into ProofLib): the loop from `s`, then any ProofLib
  `Reaches` segment from the exit `pcAt base 17`, as one `StepReachesExt` from `s` with ProofLib's
  adequacy-theorem post (as `SveTail.tail_then_segment`).
-/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000

namespace FPLean.Spikes.Body

open AsmCore Arm64 Arm64.Process AtomSep FPLean.Trusted FPLean.TorchSum FPLean.Spikes.SveTail
open FPLean.Spikes.VSum

/-! ## 16-byte loads -/

theorem append32_4x8_eq (hi32 : BitVec 32) (b3 b2 b1 b0 : BitVec 8) :
    (hi32 ++ b3 ++ b2 ++ b1 ++ b0 : BitVec 64) = (hi32 ++ (b3 ++ b2 ++ b1 ++ b0 : BitVec 32)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _hi
  simp only [BitVec.getLsbD_append]
  by_cases h32 : i < 32
  · simp only [show i - 8 - 8 - 8 < 8 by omega, h32, ↓reduceIte]
  · simp only [show ¬(i < 8) by omega, show ¬(i - 8 < 8) by omega, show ¬(i - 8 - 8 < 8) by omega,
      show ¬(i - 8 - 8 - 8 < 8) by omega, h32, ↓reduceIte]
    exact congrArg hi32.getLsbD (by omega)

theorem read64_eq {V : Type} (m : Mem V) (a : BitVec 64) :
    m.read64 a = m.read32 (a + 4#64) ++ m.read32 a := by
  simp only [Mem.read64, Mem.read32, BitVec.add_assoc, BitVec.reduceAdd]
  exact append32_4x8_eq _ _ _ _ _

/-- A 16-byte load is four 4-byte words, grouped as `lanes22`. -/
theorem read128_eq {V : Type} (m : Mem V) (a : BitVec 64) :
    m.read128 a = (m.read32 (a + 12#64) ++ m.read32 (a + 8#64)) ++ (m.read32 (a + 4#64) ++ m.read32 a) := by
  rw [Mem.read128, read64_eq, read64_eq]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

theorem allPerm_add {V : Type} (m : Mem V) (q : Option Perm → Bool) :
    ∀ (n k : Nat) (a : BitVec 64), m.allPerm q a (n + k) = (m.allPerm q a n && m.allPerm q (a + BitVec.ofNat 64 n) k) := by
  intro n
  induction n with
  | zero => intro k a; simp [Mem.allPerm]
  | succ n ih =>
    intro k a
    rw [Nat.add_right_comm, Mem.allPerm, ih, Mem.allPerm, Bool.and_assoc, BitVec.add_assoc,
      BitVec.ofNat_add, BitVec.add_comm (1#64)]

theorem allMeta_add {V : Type} [VmMeta V] (m : Mem V) :
    ∀ (n k : Nat) (a : BitVec 64), m.allMetaReadable a (n + k) = (m.allMetaReadable a n && m.allMetaReadable (a + BitVec.ofNat 64 n) k) := by
  intro n
  induction n with
  | zero => intro k a; simp [Mem.allMetaReadable]
  | succ n ih =>
    intro k a
    rw [Nat.add_right_comm, Mem.allMetaReadable, ih, Mem.allMetaReadable, Bool.and_assoc,
      BitVec.add_assoc, BitVec.ofNat_add, BitVec.add_comm (1#64)]

theorem canRead_add {V : Type} [VmMeta V] (m : Mem V) (a : BitVec 64) (n k : Nat)
    (h1 : m.canRead a n = true) (h2 : m.canRead (a + BitVec.ofNat 64 n) k = true) :
    m.canRead a (n + k) = true := by
  simp only [Mem.canRead, Bool.and_eq_true] at h1 h2 ⊢
  rw [allPerm_add, allMeta_add]
  simp [h1.1, h1.2, h2.1, h2.2]

theorem canRead_16 {V : Type} [VmMeta V] (m : Mem V) (a : BitVec 64)
    (h0 : m.canRead a 4 = true) (h1 : m.canRead (a + 4#64) 4 = true)
    (h2 : m.canRead (a + 8#64) 4 = true) (h3 : m.canRead (a + 12#64) 4 = true) :
    m.canRead a 16 = true := by
  have e1 : a + 4#64 + BitVec.ofNat 64 4 = a + 8#64 := by rw [BitVec.add_assoc]; rfl
  have e2 : a + 4#64 + BitVec.ofNat 64 4 + BitVec.ofNat 64 4 = a + 12#64 := by
    rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  have c23 := canRead_add m (a + 8#64) 4 4 h2 (by rw [BitVec.add_assoc]; exact h3)
  have c123 := canRead_add m (a + 4#64) 4 8 h1 (by rw [e1]; exact c23)
  exact canRead_add m a 4 12 h0 (by exact c123)

/-! ## The data hypothesis from the array -/

/-- The element function of a buffer `xs`. -/
def elems (xs : List (BitVec 32)) : Nat → BitVec 32 := fun i => xs.getD i 0#32

theorem addr_elem (x : BitVec 64) (r j k l : Nat) :
    x + BitVec.ofNat 64 (128 * r) + BitVec.ofNat 64 (128 * j) + BitVec.ofNat 64 (16 * k) +
      BitVec.ofNat 64 (4 * l) = x + BitVec.ofNat 64 (4 * (32 * (r + j) + 4 * k + l)) := by
  simp only [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  congr 2; omega

/-- **Rows from bytes.** Rows `r .. r + m - 1` of the float array `xs` at `x` (with `32 (r + m)`
    elements present) satisfy `bodyLoop`'s data hypothesis at `p = x + 128 r`. -/
theorem rowData_of_bytes {m : Memory} {x : BitVec 64} {xs : List (BitVec 32)} (r n : Nat)
    (hn : 32 * (r + n) ≤ xs.length)
    (hb : ∀ i (hi : i < (FPLean.Spikes.Sum.floatBytes xs).length),
      (m.perm (x + BitVec.ofNat 64 i)).r = true ∧ m.isLazyFree (x + BitVec.ofNat 64 i) = false ∧
      m.read8 (x + BitVec.ofNat 64 i) = (FPLean.Spikes.Sum.floatBytes xs)[i]) :
    ∀ j k, j < n → k < 8 →
      m.canRead (x + BitVec.ofNat 64 (128 * r) + BitVec.ofNat 64 (128 * j) + BitVec.ofNat 64 (16 * k)) 16 = true ∧
      m.read128 (x + BitVec.ofNat 64 (128 * r) + BitVec.ofNat 64 (128 * j) + BitVec.ofNat 64 (16 * k)) =
        rowV (elems xs) (r + j) k := by
  intro j k hj hk
  have he := tailData_of_bytes hb
  have hw : ∀ l, l < 4 →
      m.canRead (x + BitVec.ofNat 64 (128 * r) + BitVec.ofNat 64 (128 * j) + BitVec.ofNat 64 (16 * k) +
        BitVec.ofNat 64 (4 * l)) 4 = true ∧
      m.read32 (x + BitVec.ofNat 64 (128 * r) + BitVec.ofNat 64 (128 * j) + BitVec.ofNat 64 (16 * k) +
        BitVec.ofNat 64 (4 * l)) = elems xs (32 * (r + j) + 4 * k + l) := by
    intro l hl
    rw [addr_elem]
    have hi : 32 * (r + j) + 4 * k + l < xs.length := by omega
    obtain ⟨c, v⟩ := he _ hi
    refine ⟨c, ?_⟩
    rw [v, elems, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rfl
  obtain ⟨c0, v0⟩ := hw 0 (by omega)
  obtain ⟨c1, v1⟩ := hw 1 (by omega)
  obtain ⟨c2, v2⟩ := hw 2 (by omega)
  obtain ⟨c3, v3⟩ := hw 3 (by omega)
  simp only [Nat.mul_zero, BitVec.add_zero, Nat.add_zero] at c0 v0
  refine ⟨canRead_16 m _ c0 c1 c2 c3, ?_⟩
  rw [read128_eq]
  have e4 : ∀ a : BitVec 64, a + BitVec.ofNat 64 (4 * 1) = a + 4#64 := fun _ => rfl
  have e8 : ∀ a : BitVec 64, a + BitVec.ofNat 64 (4 * 2) = a + 8#64 := fun _ => rfl
  have e12 : ∀ a : BitVec 64, a + BitVec.ofNat 64 (4 * 3) = a + 12#64 := fun _ => rfl
  rw [e4] at v1; rw [e8] at v2; rw [e12] at v3
  rw [v0, v1, v2, v3, rowV, lanes22]
  simp only [Nat.add_zero, Nat.mul_add]

/-- **Rows from the points-to resource** (read-only fraction, the form of the contract's input). -/
theorem rowData_of_ptsTo {s : State} {h : GroundHeap} {x : BitVec 64} {xs : List (BitVec 32)}
    {P : SepProp} (r n : Nat) (hn : 32 * (r + n) ≤ xs.length)
    (hp : GroundHoldsAt s h (ptsTo x .discarded (FPLean.Spikes.Sum.floatBytes xs) ∗ P)) :
    ∀ j k, j < n → k < 8 →
      s.mem.canRead (x + BitVec.ofNat 64 (128 * r) + BitVec.ofNat 64 (128 * j) + BitVec.ofNat 64 (16 * k)) 16 = true ∧
      s.mem.read128 (x + BitVec.ofNat 64 (128 * r) + BitVec.ofNat 64 (128 * j) + BitVec.ofNat 64 (16 * k)) =
        rowV (elems xs) (r + j) k :=
  rowData_of_bytes r n hn (GroundHoldsAt.ptsTo_discarded_sound (hp.entails (sepConj_elim_left _ _))).2

/-! ## ProofLib's register view at the loop exit -/

/-- ProofLib registers after `m` rows: `x0`, `NZCV`, `FPSR`, the eight accumulators and the scratch
    registers `V10, V11, V21, V22` (data-dependent) updated. -/
def loopRegs (rb : MachineRegs) (p : BitVec 64) (x : Nat → BitVec 32) (acc : List SumTree)
    (r m : Nat) (v10 v11 v21 v22 : BitVec 128) : MachineRegs :=
  let a := addRows 32 acc r m
  { rb with
    x0 := p + BitVec.ofNat 64 (128 * m)
    pstate := AtomSep.subPState (p + BitVec.ofNat 64 (128 * m)) rb.x5
    fpsr := rb.fpsr ||| loopFlags x acc r m
    simd := { rb.simd with
      v0 := accV x a 7, v1 := accV x a 0, v2 := accV x a 1, v3 := accV x a 2, v4 := accV x a 3,
      v5 := accV x a 4, v6 := accV x a 5, v7 := accV x a 6,
      v10 := v10, v11 := v11, v21 := v21, v22 := v22 } }

set_option maxHeartbeats 1000000 in
theorem ofState_loopPost {s t : State} {base p : BitVec 64} {x : Nat → BitVec 32}
    {acc : List SumTree} {r m : Nat} (h : LoopPost s base p x acc r m t) :
    MachineRegs.ofState t = loopRegs (MachineRegs.ofState s) p x acc r m
      (t.vregs.read 10#5) (t.vregs.read 11#5) (t.vregs.read 21#5) (t.vregs.read 22#5) := by
  have r' : ∀ i : BitVec 5, i ≠ 0#5 → t.regs.read i = s.regs.read i := h.regs
  have v : ∀ i : BitVec 5, bodyWrites i = false → t.vregs.read i = s.vregs.read i := h.vregs
  have a0 := h.accs 0 (by omega); have a1 := h.accs 1 (by omega); have a2 := h.accs 2 (by omega)
  have a3 := h.accs 3 (by omega); have a4 := h.accs 4 (by omega); have a5 := h.accs 5 (by omega)
  have a6 := h.accs 6 (by omega); have a7 := h.accs 7 (by omega)
  simp only [accReg, Nat.reduceAdd, Nat.reduceMod] at a0 a1 a2 a3 a4 a5 a6 a7
  simp only [MachineRegs.ofState, loopRegs, SimdRegs.ofVRegFile, h.sp, h.fpsr, h.pst, h.x0,
    r' 1#5 (by decide), r' 2#5 (by decide), r' 3#5 (by decide), r' 4#5 (by decide), r' 5#5 (by decide),
    r' 6#5 (by decide), r' 7#5 (by decide), r' 8#5 (by decide), r' 9#5 (by decide),
    r' 10#5 (by decide), r' 11#5 (by decide), r' 12#5 (by decide), r' 13#5 (by decide),
    r' 14#5 (by decide), r' 15#5 (by decide), r' 16#5 (by decide), r' 17#5 (by decide),
    r' 18#5 (by decide), r' 19#5 (by decide), r' 20#5 (by decide), r' 21#5 (by decide),
    r' 22#5 (by decide), r' 23#5 (by decide), r' 24#5 (by decide), r' 25#5 (by decide),
    r' 26#5 (by decide), r' 27#5 (by decide), r' 28#5 (by decide), r' 29#5 (by decide),
    r' 30#5 (by decide),
    a0, a1, a2, a3, a4, a5, a6, a7,
    v 8#5 (by decide), v 9#5 (by decide), v 12#5 (by decide), v 13#5 (by decide), v 14#5 (by decide),
    v 15#5 (by decide), v 16#5 (by decide), v 17#5 (by decide), v 18#5 (by decide),
    v 19#5 (by decide), v 20#5 (by decide), v 23#5 (by decide), v 24#5 (by decide),
    v 25#5 (by decide), v 26#5 (by decide), v 27#5 (by decide), v 28#5 (by decide),
    v 29#5 (by decide), v 30#5 (by decide), v 31#5 (by decide)]
  done

/-! ## Out of the loop, back into ProofLib -/

/-- The loop's hypotheses on its entry state `s` (as in `bodyLoop`). -/
structure LoopPre (s : State) (base p : BitVec 64) (x : Nat → BitVec 32) (acc : List SumTree)
    (r m : Nat) : Prop where
  pos : 0 < m
  nowrap : 128 * m < 2 ^ 64
  len : acc.length = 32
  run : s.status = .Running
  pc : s.pc = base
  code : BodyCode s.mem base
  x0 : s.regs.read 0#5 = p
  x5 : s.regs.read 5#5 = p + BitVec.ofNat 64 (128 * m)
  accs : ∀ k, k < 8 → s.vregs.read (accReg k) = accV x acc k
  data : ∀ j k, j < m → k < 8 →
    s.mem.canRead (p + BitVec.ofNat 64 (128 * j) + BitVec.ofNat 64 (16 * k)) 16 = true ∧
    s.mem.read128 (p + BitVec.ofNat 64 (128 * j) + BitVec.ofNat 64 (16 * k)) = rowV x (r + j) k

/-- **Re-entry.** The inner loop from `s` (all `m` rows), then any ProofLib segment from the exit
    `pcAt base 17`, as one `StepReachesExt` from `s`. ProofLib's ground hypotheses are required at
    the loop entry only; they carry across because the loop writes no memory, OS state,
    `TPIDR_EL0` or exclusive-failure oracle. -/
theorem loop_then_segment {s : State} {base p : BitVec 64} {x : Nat → BitVec 32}
    {acc : List SumTree} {r m : Nat} (hpre : LoopPre s base p x acc r m)
    {h_pre h_frame : GroundHeap} {frozenDom : BitVec 64 → Bool} {ctx P_pre : SepProp}
    {P_reg : BitVec 64 → MachineRegs → Prop} {R_post : BitVec 64 → MachineRegs → SepProp}
    [∀ pc' rb', SepNoStop (R_post pc' rb')]
    (hva : UserVaMappedMem s.mem) (hsig : SigStateInvState s)
    (hd : h_pre.Disjoint h_frame) (hm : (h_pre.union h_frame).Matches s.mem)
    (hfrozen : ∀ a, frozenDom a = true →
      (s.mem.perm a = some Perm.rx ∨ s.mem.perm a = some Perm.ro) ∧ s.mem.isLazyFree a = false)
    (hctx : memPool s.mem frozenDom ⊢ |==> ctx) (hgh : GroundHoldsAt s h_pre P_pre)
    (hreach : ∀ v10 v11 v21 v22 : BitVec 128, Reaches (fun _ => False) (pcAt base 17)
      (ctx ∗ regsOwn (loopRegs (MachineRegs.ofState s) p x acc r m v10 v11 v21 v22) ∗ P_pre)
      (fun pc' => ∃ₛ rb', ⌜P_reg pc' rb'⌝ ∗ regsOwn rb' ∗ R_post pc' rb')) :
    StepReachesExt Program.pureMem (fun sf =>
      ∃ h_post : GroundHeap,
        sf.status = .Running ∧
        P_reg sf.pc (MachineRegs.ofState sf) ∧
        h_post.Disjoint h_frame ∧
        (h_post.union h_frame).Matches sf.mem ∧
        GroundHoldsAt sf h_post (R_post sf.pc (MachineRegs.ofState sf))) s := by
  obtain ⟨hpos, hnw, hl, hrun, hpc, hc, hx0, hx5, hacc, hdata⟩ := hpre
  refine StepReachesExt.trans
    (bodyLoop Program.pureMem base x m s p acc r hpos hnw hl hrun hpc hc hx0 hx5 hacc hdata)
    fun t ht => ?_
  have hregs := ofState_loopPost ht
  have hrun' := ht.run; have hpc' := ht.pc; have hmem := ht.mem; have hos := ht.os
  have htp := ht.tp; have hex := ht.ex
  have hgh' := groundHoldsAt_congr hmem hos htp hex hgh
  have h := Reaches.ground_adequacy_stepReaches (P_reg := P_reg) (R_post := R_post)
    hrun' hpc' (by rw [hmem]; exact hva) (sigStateInv_congr hos hsig) hd (by rw [hmem]; exact hm)
    (by rw [hmem]; exact hfrozen) (by rw [hmem]; exact hctx) hgh'
    (by rw [hregs]; exact hreach _ _ _ _)
  exact stepReachesExt_of_stepReaches_running h (fun _ ⟨_, hr, _⟩ => hr)

/-! ## The code hypothesis from the code bytes -/

/-- Little-endian bytes of the body (68 bytes). -/
def bodyBytes : List (BitVec 8) := FPLean.Spikes.Sum.floatBytes bodyWords

theorem bodyBytes_word : ∀ k (hk : k < 17), word32OfBytesLE bodyBytes (4 * k) = bodyWords[k] := by
  decide

/-- `BodyCode` from the code bytes mapped `r-x` at `base` (as ProofLib's `codeAt` soundness lemma
    gives it). -/
theorem bodyCode_of_codeAt {m : Memory} {base : BitVec 64} (h4 : base.toNat % 4 = 0)
    (hnw : base.toNat + 68 ≤ 2 ^ 64) (hc : CodeAt bodyBytes base m) : BodyCode m base := by
  intro k hk
  have hl : bodyBytes.length = 68 := rfl
  rw [pcAt, fetchWord_of_codeAt k h4 (by rw [hl]; omega) (by rw [hl]; exact hnw) hc,
    bodyBytes_word k hk]
  rfl

end FPLean.Spikes.Body
