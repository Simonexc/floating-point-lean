-- STATUS: EVIDENCE (not an approved statement)
import FPLean.Spikes.Integration.Compose
import FPLean.Spikes.Body.Glue
import FPLean.Spikes.Cascade.Proof

/-!
# Integration skeleton, item 2: the `body` and `prom` fields from the proved spikes (untrusted, proved)

* `body_field`: `RegionFacts.body` from `Body.bodyLoop` (Spike A, all `2^lp` rows of a block);
* `prom_field`: `RegionFacts.prom` from `Cascade.promoteStep` (Spike B).

Neither lemma was changed, and no field had to change to fit them. The adapters needed:
1. **Code words.** A field is stated for any `code`; the spikes need their words at their offset.
   `CodeHasWords code off ws` (the little-endian words of `code` at `off`) is the one extra
   hypothesis; for the pinned binary it is a closed fact about its bytes (the spikes' `Atoms.lean`
   `#guard` pins check the same words against the raw listing). `fetch_of_codeHas` turns it into
   the spikes' `BodyCode`/`PromCode`.
2. **Input bytes.** `MemOK.input` (bytes readable, metadata readable) gives `bodyLoop`'s row-data
   hypothesis through `Body.rowData_of_bytes` (metadata readable ⇒ not `MADV_FREE`).
3. **Bounds.** `(b+1)·2^lp ≤ m < 2^56` gives `128·2^lp < 2^64` and `i < 2^64`; `lp ≤ 14`
   (`levelPower_le`) gives `promoteStep`'s mask bound.
4. **Transport.** The spikes' exits say what changed relative to their entry (`LoopPost`,
   `PromPost`); the cut predicates are absolute. Every carried fact is a register the block does
   not write (`bodyWrites`, `l1Reg`/`l2Reg`/`l3Reg` disjointness by `decide`) or unchanged memory.
-/

set_option autoImplicit false

namespace FPLean.Spikes.Integration

open AsmCore Arm64 FPLean.Trusted FPLean.TorchSum FPLean.Spikes.Body FPLean.Spikes.Cascade
open FPLean.Spikes.SveTail

/-! ## Code words -/

/-- `code` holds the words `ws` (little-endian) from byte offset `off`. -/
def CodeHasWords (code : List (BitVec 8)) (off : Nat) (ws : List (BitVec 32)) : Prop :=
  off + 4 * ws.length ≤ code.length ∧ ∀ k, k < ws.length → word32OfBytesLE code (off + 4 * k) = ws.getD k 0#32

theorem pcOf_add (E : Env) (off j : Nat) :
    E.pcOf off + BitVec.ofNat 64 j = E.pcOf (off + j) := by
  simp only [Env.pcOf, BitVec.add_assoc, BitVec.ofNat_add_ofNat]

theorem fetch_of_codeHas {code : List (BitVec 8)} {E : Env} {m : Memory} (hm : MemOK code E m)
    {off : Nat} {ws : List (BitVec 32)} (hc : CodeHasWords code off ws) (h4 : off % 4 = 0) (k : Nat)
    (hk : k < ws.length) : fetchWord m (pcAt (E.pcOf off) k) = some (ws.getD k 0#32) := by
  have hj : 4 * ((off + 4 * k) / 4) = off + 4 * k := by omega
  have hc1 := hc.1
  have := FPLean.Spikes.VSum.fetchWord_of_codeAt ((off + 4 * k) / 4) hm.align (by omega)
    (by have := hm.place; omega) hm.codeAt
  rw [hj, hc.2 k hk] at this
  rw [pcAt, pcOf_add]
  exact this

/-! ## Small facts -/

theorem isLazyFree_of_meta {m : Memory} {a : BitVec 64} (h : m.metaReadable a = true) :
    m.isLazyFree a = false := by
  unfold Mem.metaReadable at h
  unfold Mem.isLazyFree
  cases hc : m.cells a with
  | none => rfl
  | some cell =>
    rcases cell with ⟨pm, b⟩
    rcases pm with _ | ⟨p, v⟩
    · rfl
    · rw [hc] at h
      change (!v.lazyFree) = true at h
      simpa using h

theorem keep_of_eq {E : Env} {b : Bool} {s t : State} (hm : t.mem = s.mem)
    (hr : ∀ i : BitVec 5, i ≠ 0#5 → t.regs.read i = s.regs.read i) : Keep E b s t where
  perm a := by rw [hm]
  mread a := by rw [hm]
  lazy a := by rw [hm]
  bytes a _ _ := by rw [hm]
  hi i h1 _ := hr i (by intro h; subst h; simp at h1)

/-- The registers `Ctl` names. -/
def ctlRegs : List (BitVec 5) :=
  [1#5, 2#5, 3#5, 4#5, 7#5, 8#5, 9#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 30#5]

theorem ctl_congr {E : Env} {s t : State} (hc : Ctl E s)
    (h : ∀ i, i ∈ ctlRegs → t.regs.read i = s.regs.read i) : Ctl E t := by
  obtain ⟨c1, c2, c3, c4, c7, c8, c9, c12, c13, c14, c15, c16, c17, c18, c19, c30⟩ := hc
  exact ⟨(h _ (by decide)).trans c1, (h _ (by decide)).trans c2, (h _ (by decide)).trans c3,
    (h _ (by decide)).trans c4, (h _ (by decide)).trans c7, (h _ (by decide)).trans c8,
    (h _ (by decide)).trans c9, (h _ (by decide)).trans c12, (h _ (by decide)).trans c13,
    (h _ (by decide)).trans c14, (h _ (by decide)).trans c15, (h _ (by decide)).trans c16,
    (h _ (by decide)).trans c17, (h _ (by decide)).trans c18, (h _ (by decide)).trans c19,
    (h _ (by decide)).trans c30⟩

theorem slots_congr {E : Env} {b : Bool} {s t : State} (hm : t.mem = s.mem) (h : Slots E b s.mem) :
    Slots E b t.mem := hm ▸ h

theorem blkCtl_congr {E : Env} {b : Nat} {s t : State} (h : BlkCtl E b s)
    (hr : ∀ i : BitVec 5, i ≠ 0#5 → t.regs.read i = s.regs.read i) : BlkCtl E b t :=
  ⟨(hr _ (by decide)).trans h.x5, (hr _ (by decide)).trans h.x6, (hr _ (by decide)).trans h.x10,
    (hr _ (by decide)).trans h.x11, (hr _ (by decide)).trans h.x20, (hr _ (by decide)).trans h.x21⟩

theorem addRows_len : ∀ (c : Nat) (acc : List SumTree) (r : Nat), acc.length = 32 →
    (addRows 32 acc r c).length = 32
  | 0, _, _, h => h
  | c + 1, acc, r, h => addRows_len c _ _ (by simp [addVec, rowLeaves, h])

theorem m_lt (E : Env) (hv : E.Valid) : E.m < 2 ^ 56 := by
  have := hv.2.1
  simp only [V2.visMaxN] at this
  simp only [Env.m]; omega

theorem ceilLog2_le {m : Nat} (h : m < 2 ^ 56) : ceilLog2 m ≤ 56 := by
  unfold ceilLog2
  split
  · omega
  · have : Nat.log2 (m - 1) < 56 := (Nat.log2_lt (by omega)).2 (by omega)
    omega

theorem levelPower_le {m : Nat} (h : m < 2 ^ 56) : levelPower m ≤ 14 := by
  have := ceilLog2_le h
  simp only [levelPower, numLevels]; omega

theorem mask_bound (lp : Nat) (h : lp ≤ 14) : (2 ^ lp - 1) <<< (2 * lp) < 2 ^ 64 := by
  rw [Nat.shiftLeft_eq]
  have h1 : 2 ^ lp - 1 < 2 ^ lp := Nat.sub_lt (Nat.two_pow_pos _) (by decide)
  have h2 : (2 ^ lp - 1) * 2 ^ (2 * lp) < 2 ^ lp * 2 ^ (2 * lp) :=
    Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos _)
  have h3 : 2 ^ lp * 2 ^ (2 * lp) ≤ 2 ^ 42 := by
    rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have : (2 : Nat) ^ 42 < 2 ^ 64 := by decide
  omega

theorem addr_blk (inP : BitVec 64) (b S : Nat) :
    inP + BitVec.ofNat 64 (128 * (b * S)) + BitVec.ofNat 64 (128 * S) =
      inP + BitVec.ofNat 64 (128 * ((b + 1) * S)) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  congr 2
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]

/-! ## `body` from `Body.bodyLoop` -/

theorem body_field {code : List (BitVec 8)} (hcw : CodeHasWords code 0x180 bodyWords) :
    ∀ E b a f, Region code E false (CutBody E b a f)
      (CutReload E b a (f ||| loopFlags E.x (zeros 32) (b * E.S) E.S)) := by
  intro E b a f s hv _ hm hs
  obtain ⟨hpc, hmid, hblk, hx0, hlv, hb, hsp, hl0, hl1, hl2, hl3⟩ := hs
  have hS : 0 < E.S := by unfold Env.S; exact Nat.two_pow_pos _
  have hm56 := m_lt E hv
  have hSm : E.S ≤ E.m := by
    have : 1 * E.S ≤ (b + 1) * E.S := Nat.mul_le_mul_right _ (by omega)
    omega
  have hcode : BodyCode s.mem (E.pcOf 0x180) := fun k hk =>
    (fetch_of_codeHas hm hcw (by decide) k (by rw [bodyWords_length]; exact hk)).trans (by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [bodyWords_length]; exact hk)]
      rfl)
  have hn : 32 * (b * E.S + E.S) ≤ E.xs.length := by
    have h1 : (b + 1) * E.S ≤ E.n / 32 := hb
    have h2 : b * E.S + E.S = (b + 1) * E.S := by rw [Nat.add_mul, Nat.one_mul]
    rw [h2]
    have := Nat.div_mul_le_self E.n 32
    simp only [Env.n] at *
    omega
  have hbytes : ∀ i (hi : i < (FPLean.Spikes.Sum.floatBytes E.xs).length),
      (s.mem.perm (E.inP + BitVec.ofNat 64 i)).r = true ∧ s.mem.isLazyFree (E.inP + BitVec.ofNat 64 i) = false ∧
      s.mem.read8 (E.inP + BitVec.ofNat 64 i) = (FPLean.Spikes.Sum.floatBytes E.xs)[i] := by
    intro i hi
    have hl : (FPLean.Spikes.Sum.floatBytes E.xs).length = 4 * E.n :=
      FPLean.Spikes.Sum.floatBytes_length E.xs
    obtain ⟨p, mr, v⟩ := hm.input i (by omega)
    refine ⟨p, isLazyFree_of_meta mr, ?_⟩
    rw [v]
    have hi' : i < (List.flatMap leBytes32 E.xs).length := hi
    simp only [V2.floatBytes, FPLean.Spikes.Sum.floatBytes, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi', Option.getD_some]
  have hdata := rowData_of_bytes (m := s.mem) (x := E.inP) (b * E.S) E.S hn hbytes
  have hloop := bodyLoop Program.pureMem (E.pcOf 0x180) E.x E.S s _ (zeros 32) (b * E.S) hS
    (by omega) (by simp [zeros]) hmid.run hpc hcode hx0
    (by rw [hblk.x5, addr_blk]) (fun k hk => hl0 k hk) hdata
  refine StepReachesExt.trans hloop fun t ht => StepReachesExt.here ⟨keep_of_eq ht.mem ht.regs, ?_⟩
  have hr : ∀ i : BitVec 5, i ≠ 0#5 → t.regs.read i = s.regs.read i := ht.regs
  have hvr : ∀ i : BitVec 5, bodyWrites i = false → t.vregs.read i = s.vregs.read i := ht.vregs
  refine ⟨?_, ⟨ht.run, ht.sp.trans hmid.sp, ht.vl.trans hmid.vl, ?_,
    ctl_congr hmid.ctl fun i hi => hr i (by revert i; decide), slots_congr ht.mem hmid.slots,
    fun h => absurd h (by decide)⟩, blkCtl_congr hblk hr, ?_, hlv, hb, ht.mem ▸ hsp, ?_, ?_, ?_, ?_⟩
  · rw [ht.pc, pcAt, pcOf_add]
  · rw [ht.fpsr, hmid.fpsr, BitVec.or_assoc]
  · rw [ht.x0, addr_blk]
  · intro k hk
    rw [ht.accs k hk, blkRows, hlv.1]
  · intro k hk _
    rw [hvr _ (by revert k; decide), hl1 k hk (by simp)]
  · intro k hk hsk
    rw [hvr _ (by revert k hsk; decide), hl2 k hk (by simp)]
  · intro k hk hsk
    rw [hvr _ (by revert k hsk; decide), hl3 k hk (by simp)]

/-! ## `prom` from `Cascade.promoteStep` -/

theorem prom_field {code : List (BitVec 8)} (hcp : CodeHasWords code 0x1d0 promWords)
    (hcz : CodeHasWords code 0x484 zl1Words) :
    ∀ E b a f, Region code E false (CutProm E b a f)
      (CutCount E b (promote 32 E.lp ((b + 1) * E.S) (blkRows E b a))
        (f ||| promFlags E.x E.lp ((b + 1) * E.S) (blkRows E b a))) := by
  intro E b a f s hv _ hm hs
  obtain ⟨hpc, hmid, hblk, hx0, hlv, hb, hl0, hl1, hl2, hl3⟩ := hs
  have hm56 := m_lt E hv
  have hcode : PromCode s.mem (E.pcOf 0x1d0) := by
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · rw [fetch_of_codeHas hm hcp (by decide) k (by rw [promWords_length]; exact hk),
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [promWords_length]; exact hk)]
      rfl
    · have e : pcAt (E.pcOf 0x1d0) (173 + k) = pcAt (E.pcOf 0x484) k := by
        simp only [pcAt, pcOf_add]; congr 1; omega
      rw [e, fetch_of_codeHas hm hcz (by decide) k (by rw [zl1Words_length]; exact hk),
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [zl1Words_length]; exact hk)]
      rfl
  have hl0' : (blkRows E b a).l0.length = 32 := addRows_len _ _ _ (by rw [hlv.1]; simp [zeros])
  have hpre : PromPre s (E.pcOf 0x1d0) E.x E.lp ((b + 1) * E.S) (blkRows E b a) :=
    ⟨hmid.run, hpc, hcode, hl0, fun k hk => hl1 k hk (by simp), fun k hk => hl2 k hk (by simp),
      fun k hk => hl3 k hk (by simp), hblk.x6, hblk.x20, hblk.x11⟩
  have hstep := promoteStep _ _ Program.pureMem s (E.pcOf 0x1d0) E.x E.lp
    ((b + 1) * E.S) (blkRows E b a) hl0' hlv.2.1 hlv.2.2.1 hlv.2.2.2 (by omega)
    (mask_bound _ (levelPower_le hm56)) hpre
  refine StepReachesExt.trans hstep fun t ht => StepReachesExt.here
    ⟨keep_of_eq ht.mem fun i _ => ht.regs i, ?_⟩
  have hr : ∀ i : BitVec 5, t.regs.read i = s.regs.read i := ht.regs
  obtain ⟨p0, p1, p2, p3⟩ := promote_length E.lp ((b + 1) * E.S) (blkRows E b a) hl0' hlv.2.1
    hlv.2.2.1 hlv.2.2.2
  refine ⟨?_, ⟨ht.run, ht.sp.trans hmid.sp, ht.vl.trans hmid.vl, ?_,
    ctl_congr hmid.ctl fun i _ => hr i, slots_congr ht.mem hmid.slots,
    fun h => absurd h (by decide)⟩, blkCtl_congr hblk fun i _ => hr i, (hr _).trans hx0,
    ⟨promote_l0 _ _ _ _, p1, p2, p3⟩, hb, fun k hk _ => ht.l1 k hk, fun k hk _ => ht.l2 k hk,
    fun k hk _ => ht.l3 k hk⟩
  · rw [ht.pc, pcAt, pcOf_add]
  · rw [ht.fpsr, hmid.fpsr, BitVec.or_assoc]

end FPLean.Spikes.Integration
