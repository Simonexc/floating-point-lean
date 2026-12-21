import FPLean.Spikes.SveTail.PrefixP
import FPLean.Spikes.SveTail.Atoms
import FPLean.Spikes.SveTail.Reentry

/-!
# One concrete chain: real prefix → predicated SVE tail → ProofLib suffix (untrusted, proved)

Round-2 item S12, second half (`reports/reviews/2026-12-21-astra-round2.md`). The generic lemmas of
`Reentry.lean` are instantiated on 17 consecutive instruction words of the SVE128
`vectorized_inner_sum<float>` (`kernels/torch_sum/wheel/vis_float_SVE128.raw.s`, `0x33dc77c` to
`0x33dc7bc`; pinned below with `#guard`s, as in `Atoms.lean`):

```
+0x00  4e21d461  fadd v1.4s, v3.4s, v1.4s    ┐ prefix: restricted class (`PrefixP.lean`):
+0x04  eb05007f  cmp  x3, x5                 │ the vector FADD by `rreach_faddV4S` (trusted
+0x08  54000a8d  b.le 0x33dc8d4              │ extension), the rest by `rreach_base`;
+0x0c  8b1e0106  add  x6, x8, x30            │ `P0..P15`, `FFR`, `VL` carried by
+0x10  0f000402  movi v2.2s, #0              │ `RReachesExt.with_sve`
+0x14  8b0010c6  add  x6, x6, x0, lsl #4     │
+0x18  d2800000  mov  x0, #0                 │
+0x1c  8b060226  add  x6, x17, x6            │
+0x20  cb050065  sub  x5, x3, x5             ┘
+0x24  …         the 7 words of `tailWords`    `sveTailBlock`, through `tail_then_segment`
+0x40  5e0c0408  mov  s8, v0.s[1]              suffix: a ProofLib `Reaches` segment (`sym_steps!`)
+0x44            (stop; `ldr s3, [x14]` in the binary)
```

`sve_chain` is one `StepReachesExt Program.pureMem` fact from the prefix entry `s0` to `+0x44`. Its
hypotheses are about `s0` only: `.Running`, `pc`, `VL = 128`, the 68 code bytes (`CodeAt`), the
branch condition `x3 >s x5` (the `b.le` falls through into the tail), the remainder
`x3 - x5 = |xs| ≤ 8`, the data pointer `x17 + x8 + x30 + (x0 << 4) = p`, and ProofLib's ground
resources (a read-only `ptsTo p` on the elements, a frame `F`, heap disjointness and match).
Nothing about the tail's entry state is assumed: `x0 = 0`, `x5`, `x6`, `s2 = +0.0` and the code
words come out of the prefix, and `VL` out of `with_sve`.

The suffix `Reaches` that `tail_then_segment` requires for **every** `V3` value is discharged here by
one ProofLib proof that is generic in the whole register file (`suffix_seg`); the final register
predicate quantifies `V3` existentially and does not depend on it.
-/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000

namespace FPLean.Spikes.SveTail

open AsmCore Arm64 Arm64.Process AtomSep AtomSep.ObjLink FPLean.Trusted

/-! ## The code -/

/-- The 9 prefix words at `0x33dc77c..0x33dc79c`. -/
def prefixWords : List (BitVec 32) :=
  [0x4e21d461#32, 0xeb05007f#32, 0x54000a8d#32, 0x8b1e0106#32, 0x0f000402#32, 0x8b0010c6#32,
    0xd2800000#32, 0x8b060226#32, 0xcb050065#32]

/-- The suffix word at `0x33dc7bc`. -/
def suffixWords : List (BitVec 32) := [0x5e0c0408#32]

/-- All 17 words, `0x33dc77c..0x33dc7bc`. -/
def chainWords : List (BitVec 32) := prefixWords ++ tailWords ++ suffixWords

theorem chainWords_length : chainWords.length = 17 := rfl

-- every word at its address in the wheel disassembly
#guard ((List.range 17).zipWith (fun k (w : BitVec 32) =>
    s!" {String.ofList (Nat.toDigits 16 (0x33dc77c + 4 * k))}: {hex8 w}") chainWords).all
  (fun l => (rawSve128.splitOn l).length = 2)

/-- The 68 little-endian code bytes (literal, so that ProofLib's fetch reduces). -/
def chainBytes : List (BitVec 8) :=
  [0x61#8, 0xd4#8, 0x21#8, 0x4e#8, 0x7f#8, 0x00#8, 0x05#8, 0xeb#8, 0x8d#8, 0x0a#8, 0x00#8, 0x54#8,
   0x06#8, 0x01#8, 0x1e#8, 0x8b#8, 0x02#8, 0x04#8, 0x00#8, 0x0f#8, 0xc6#8, 0x10#8, 0x00#8, 0x8b#8,
   0x00#8, 0x00#8, 0x80#8, 0xd2#8, 0x26#8, 0x02#8, 0x06#8, 0x8b#8, 0x65#8, 0x00#8, 0x05#8, 0xcb#8,
   0xe0#8, 0x1f#8, 0xa5#8, 0x25#8, 0x1f#8, 0x20#8, 0x03#8, 0xd5#8, 0xc3#8, 0x40#8, 0x40#8, 0xa5#8,
   0x00#8, 0x10#8, 0x00#8, 0x91#8, 0x62#8, 0x20#8, 0x98#8, 0x65#8, 0x00#8, 0x1c#8, 0xa5#8, 0x25#8,
   0x81#8, 0xff#8, 0xff#8, 0x54#8, 0x08#8, 0x04#8, 0x0c#8, 0x5e#8]

theorem chainBytes_eq : chainBytes = FPLean.Spikes.Sum.floatBytes chainWords := by decide

theorem chainBytes_word : ∀ k (hk : k < 17),
    word32OfBytesLE chainBytes (4 * k) = chainWords[k]'(chainWords_length ▸ hk) := by
  decide

/-- The chain's words are fetched at `base`. -/
def ChainCode {VmExt : Type} (m : Mem VmExt) (base : BitVec 64) : Prop :=
  ∀ k (hk : k < 17), fetchWord m (pcAt base k) =
    some (chainWords[k]'(chainWords_length ▸ hk))

/-- Placement constraints (as `VSum.EntryOk`). -/
def ChainEntryOk (entry : BitVec 64) : Prop := entry.toNat % 4 = 0 ∧ entry.toNat + 68 ≤ 2 ^ 48

theorem chainCode_of_codeAt {m : Memory} {base : BitVec 64} (hE : ChainEntryOk base)
    (hc : FPLean.Spikes.VSum.CodeAt chainBytes base m) : ChainCode m base := by
  intro k hk
  have hl : chainBytes.length = 68 := rfl
  rw [pcAt, FPLean.Spikes.VSum.fetchWord_of_codeAt k hE.1 (by rw [hl]; omega)
    (by rw [hl]; have := hE.2; omega) hc, chainBytes_word k hk]

theorem pcAt_pcAt (b : BitVec 64) (j k : Nat) : pcAt (pcAt b j) k = pcAt b (j + k) := by
  unfold pcAt
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.mul_add]

theorem tailCode_of_chainCode {VmExt : Type} {m : Mem VmExt} {base : BitVec 64}
    (hc : ChainCode m base) : TailCode m (pcAt base 9) := by
  intro k hk
  rw [pcAt_pcAt, hc (9 + k) (by omega)]
  rcases k with _ | _ | _ | _ | _ | _ | _ | k <;> first | rfl | omega

/-! ## The prefix: decoded instructions and the state after it -/

/-- `cmp x3, x5` (`subs xzr, x3, x5`) and `b.le +0x150`. -/
def jc : Instr := .addSubShift .W64 .SUBS .xzr (.gpr 3#5) (.gpr 5#5) .LSL 0
def jb : Instr := .bCond .LE 0x150#64

theorem pxf : decodeExt 0x4e21d461#32 = some (.faddV4S 1#5 3#5 1#5) := by decide
theorem pdc : decode 0xeb05007f#32 = some jc := rfl
theorem pdb : decode 0x54000a8d#32 = some jb := rfl
theorem pxc : decodeExt 0xeb05007f#32 = none := by decide
theorem pxb : decodeExt 0x54000a8d#32 = none := by decide
theorem prf : restrictedB 0x4e21d461#32 = true := rfl
theorem prc : restrictedB 0xeb05007f#32 = true := rfl
theorem prb : restrictedB 0x54000a8d#32 = true := rfl

def j0 : Instr := .addSubShift .W64 .ADD (.gpr 6#5) (.gpr 8#5) (.gpr 30#5) .LSL 0
def j1 : Instr := .simdImmShift false false 0#4 0#3 0#5 0#5 2#5
def j2 : Instr := .addSubShift .W64 .ADD (.gpr 6#5) (.gpr 6#5) (.gpr 0#5) .LSL 4
def j3 : Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
def j4 : Instr := .addSubShift .W64 .ADD (.gpr 6#5) (.gpr 17#5) (.gpr 6#5) .LSL 0
def j5 : Instr := .addSubShift .W64 .SUB (.gpr 5#5) (.gpr 3#5) (.gpr 5#5) .LSL 0

theorem pd0 : decode 0x8b1e0106#32 = some j0 := rfl
theorem pd1 : decode 0x0f000402#32 = some j1 := rfl
theorem pd2 : decode 0x8b0010c6#32 = some j2 := rfl
theorem pd3 : decode 0xd2800000#32 = some j3 := rfl
theorem pd4 : decode 0x8b060226#32 = some j4 := rfl
theorem pd5 : decode 0xcb050065#32 = some j5 := rfl
theorem px0 : decodeExt 0x8b1e0106#32 = none := by decide
theorem px1 : decodeExt 0x0f000402#32 = none := by decide
theorem px2 : decodeExt 0x8b0010c6#32 = none := by decide
theorem px3 : decodeExt 0xd2800000#32 = none := by decide
theorem px4 : decodeExt 0x8b060226#32 = none := by decide
theorem px5 : decodeExt 0xcb050065#32 = none := by decide
theorem pr0 : restrictedB 0x8b1e0106#32 = true := rfl
theorem pr1 : restrictedB 0x0f000402#32 = true := rfl
theorem pr2 : restrictedB 0x8b0010c6#32 = true := rfl
theorem pr3 : restrictedB 0xd2800000#32 = true := rfl
theorem pr4 : restrictedB 0x8b060226#32 = true := rfl
theorem pr5 : restrictedB 0xcb050065#32 = true := rfl
-- the class excludes the tail's SVE words and `FADDA`, and `SVC #0` (`0xd4000001`)
theorem pr_tail : tailWords.map restrictedB = [false, true, false, true, false, false, true] := rfl
theorem pr_svc : restrictedB 0xd4000001#32 = false := rfl

variable {OsExt VmExt : Type}

/-- The state after `fadd` and `cmp`. -/
def prefMid [VmMeta VmExt] (s : CpuState OsExt VmExt) : CpuState OsExt VmExt :=
  execInstPure jc (execExt (.faddV4S 1#5 3#5 1#5) s)

/-- The state after the prefix (`b.le` not taken). -/
def prefState [VmMeta VmExt] (s : CpuState OsExt VmExt) : CpuState OsExt VmExt :=
  execInstPure j5 (execInstPure j4 (execInstPure j3 (execInstPure j2 (execInstPure j1
    (execInstPure j0 (prefMid s).advancePC)))))

theorem prefMid_le [VmMeta VmExt] (s : CpuState OsExt VmExt) :
    ConditionHolds .LE (prefMid s).pstate = BitVec.sle (s.regs.read 3#5) (s.regs.read 5#5) := by
  show ConditionHolds .LE (AddWithCarry64 (s.regs.read 3#5) (~~~(shift64 (s.regs.read 5#5) .LSL 0))
    true).2 = _
  simp [shift64]

theorem exec_jb_fall [VmMeta VmExt] (t : CpuState OsExt VmExt)
    (h : ConditionHolds .LE t.pstate = false) : execInstPure jb t = t.advancePC := by
  show (if ConditionHolds .LE t.pstate then t.setPC (t.pc + 0x150#64) else t.advancePC) = _
  rw [h]; rfl

/-- The data pointer the prefix computes into `x6`. -/
def prefX6 (s : CpuState OsExt VmExt) : BitVec 64 :=
  s.regs.read 17#5 + (s.regs.read 8#5 + s.regs.read 30#5 + (s.regs.read 0#5 <<< 4))

theorem pref_x6 [VmMeta VmExt] (s : CpuState OsExt VmExt) :
    (prefState s).regs.read 6#5 = prefX6 s := by
  show (AddWithCarry64 (s.regs.read 17#5) (shift64 (AddWithCarry64 (AddWithCarry64 (s.regs.read 8#5)
    (shift64 (s.regs.read 30#5) .LSL 0) false).1 (shift64 (s.regs.read 0#5) .LSL 4) false).1 .LSL 0)
    false).1 = _
  simp [shift64, prefX6]

theorem pref_x5 [VmMeta VmExt] (s : CpuState OsExt VmExt) :
    (prefState s).regs.read 5#5 = s.regs.read 3#5 - s.regs.read 5#5 := by
  show (AddWithCarry64 (s.regs.read 3#5) (~~~(shift64 (s.regs.read 5#5) .LSL 0)) true).1 = _
  simp [shift64]

/-- **The prefix as a restricted segment** (each step by `rreach_base`, class membership by `rfl`). -/
theorem prefix_rreach [VmMeta VmExt] (prog : CpuProgram OsExt VmExt) (s : CpuState OsExt VmExt)
    (base : BitVec 64) (hrun : s.status = .Running) (hpc : s.pc = pcAt base 0)
    (hc : ChainCode s.mem base)
    (hgt : BitVec.sle (s.regs.read 3#5) (s.regs.read 5#5) = false) :
    RReachesExt prog (fun t => t = prefState s) s := by
  have hf : ∀ k (hk : k < 17) (t : CpuState OsExt VmExt), t.mem = s.mem → t.pc = pcAt base k →
      fetchWord t.mem t.pc = some (chainWords[k]'(chainWords_length ▸ hk)) := by
    intro k hk t hm hp; rw [hm, hp]; exact hc k hk
  refine rreach_faddV4S hrun (hf 0 (by decide) s rfl hpc) pxf ?_
  refine rreach_base hrun (hf 1 (by decide) _ rfl
    (by show s.pc + 4#64 = _; rw [hpc, pcAt_succ])) pdc pxc prc ?_
  refine rreach_base hrun (hf 2 (by decide) _ rfl
    (by show s.pc + 4#64 + 4#64 = _; rw [hpc, pcAt_succ, pcAt_succ])) pdb pxb prb ?_
  rw [show execInstPure jb (execInstPure jc (execExt (.faddV4S 1#5 3#5 1#5) s)) =
    (prefMid s).advancePC from exec_jb_fall _ ((prefMid_le s).trans hgt)]
  refine rreach_base hrun (hf 3 (by decide) _ rfl
    (by show s.pc + 4#64 + 4#64 + 4#64 = _; rw [hpc, pcAt_succ, pcAt_succ, pcAt_succ])) pd0 px0 pr0 ?_
  refine rreach_base hrun (hf 4 (by decide) _ rfl
    (by show s.pc + 4#64 + 4#64 + 4#64 + 4#64 = _; rw [hpc, pcAt_succ, pcAt_succ, pcAt_succ,
      pcAt_succ])) pd1 px1 pr1 ?_
  refine rreach_base hrun (hf 5 (by decide) _ rfl
    (by show s.pc + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 = _; rw [hpc, pcAt_succ, pcAt_succ, pcAt_succ,
      pcAt_succ, pcAt_succ])) pd2 px2 pr2 ?_
  refine rreach_base hrun (hf 6 (by decide) _ rfl
    (by show s.pc + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 = _; rw [hpc, pcAt_succ, pcAt_succ,
      pcAt_succ, pcAt_succ, pcAt_succ, pcAt_succ])) pd3 px3 pr3 ?_
  refine rreach_base hrun (hf 7 (by decide) _ rfl
    (by show s.pc + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 = _; rw [hpc, pcAt_succ,
      pcAt_succ, pcAt_succ, pcAt_succ, pcAt_succ, pcAt_succ, pcAt_succ])) pd4 px4 pr4 ?_
  refine rreach_base hrun (hf 8 (by decide) _ rfl
    (by show s.pc + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 = _; rw [hpc, pcAt_succ,
      pcAt_succ, pcAt_succ, pcAt_succ, pcAt_succ, pcAt_succ, pcAt_succ, pcAt_succ])) pd5 px5 pr5 ?_
  exact RReachesExt.here rfl

/-- Frame of the prefix: what ProofLib's ground resources depend on is unchanged. -/
theorem prefState_frame [VmMeta VmExt] (s : CpuState OsExt VmExt) :
    (prefState s).mem = s.mem ∧ (prefState s).os = s.os ∧ (prefState s).tpidrEl0 = s.tpidrEl0 ∧
      (prefState s).exclFails = s.exclFails ∧ (prefState s).status = s.status ∧
      (prefState s).fpsr = s.fpsr ||| FPLean.Spikes.VSum.faddV4SFlags (s.vregs.read 3#5)
        (s.vregs.read 1#5) ∧
      (prefState s).vregs.read 1#5 = FPLean.Spikes.VSum.faddV4SResult (s.vregs.read 3#5)
        (s.vregs.read 1#5) ∧
      (prefState s).vregs.read 0#5 = s.vregs.read 0#5 ∧ (prefState s).sp = s.sp :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Prefix into the block**: from `s` the prefix reaches a state satisfying the block's
    precondition `TailPre` at `pcAt base 9` with accumulator `+0.0`, with `P0..P15`, `FFR`, `VL`
    of `s` (`RReachesExt.with_sve`) and the frame of `s`. -/
theorem chain_prefix [VmMeta VmExt] (prog : CpuProgram OsExt VmExt) (s : CpuState OsExt VmExt)
    (base p : BitVec 64) (xs : List (BitVec 32)) (hrun : s.status = .Running)
    (hpc : s.pc = pcAt base 0) (hvl : s.sve.vlLen = 0#4) (hc : ChainCode s.mem base)
    (hgt : BitVec.sle (s.regs.read 3#5) (s.regs.read 5#5) = false)
    (hx5 : s.regs.read 3#5 - s.regs.read 5#5 = BitVec.ofNat 64 xs.length) (hlen : xs.length ≤ 8)
    (hx6 : prefX6 s = p)
    (hdata : ∀ i (h : i < xs.length), s.mem.canRead (p + BitVec.ofNat 64 (4 * i)) 4 = true ∧
      s.mem.read32 (p + BitVec.ofNat 64 (4 * i)) = xs[i]) :
    StepReachesExt prog (fun t => t = prefState s ∧ TailPre t (pcAt base 9) xs 0#32 p ∧ SveP t s) s := by
  refine StepReachesExt.trans (prefix_rreach prog s base hrun hpc hc hgt).with_sve fun t ⟨ht, hsv⟩ => ?_
  subst ht
  refine StepReachesExt.here ⟨rfl, ⟨hrun, ?_, hsv.2.2.trans hvl, tailCode_of_chainCode hc, rfl,
    (pref_x5 s).trans hx5, (pref_x6 s).trans hx6, hlen, hdata, rfl⟩, hsv⟩
  show s.pc + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 = _
  rw [hpc, pcAt_succ, pcAt_succ, pcAt_succ, pcAt_succ, pcAt_succ, pcAt_succ, pcAt_succ, pcAt_succ,
    pcAt_succ]

/-! ## The suffix: a ProofLib segment, generic in the register file -/

def chainAtom : CodeAtom :=
  { id := ⟨"sve_chain", 0⟩, debugName := ".text (sve chain 0x33dc77c)", align := 4,
    bytes := chainBytes, relocs := [] }

def chainPl (entry : BitVec 64) : LinkPlacement := { atomAddr := fun _ => entry }

/-- ProofLib registers after `mov s8, v0.s[1]`. -/
def sufRegs (rb : MachineRegs) : MachineRegs :=
  { rb with simd := { rb.simd with v8 := evalSimdDupScalar 12#5 rb.simd.v0 } }

/-- `mov s8, v0.s[1]` at `+0x40`, from **any** register file `rb` and frame `F`, to `+0x44`. -/
theorem suffix_seg (pl : LinkPlacement) (rb : MachineRegs) (F : SepProp) :
    Reaches (fun _ => False) (pl.atomAddr chainAtom.id + 0x40#64)
      (CodeAtomLoaded chainAtom pl ∗ regsOwn rb ∗ F)
      (fun pc' => ∃ₛ rb', ⌜pc' = pl.atomAddr chainAtom.id + 0x44#64 ∧ rb' = sufRegs rb⌝ ∗
        regsOwn rb' ∗ (CodeAtomLoaded chainAtom pl ∗ F)) := by
  sym_steps! to 0x44
  refine Reaches.mono_pre ?_ (Reaches.refl_post _ _ _)
  refine Entails.trans ?_ (sepExists_intro _ (sufRegs rb))
  refine pure_sepConj_intro_left ⟨rfl, rfl⟩ ?_
  rw [sepConj_left_comm]
  exact Entails.rfl

theorem codeAtomLoaded_of_chainCode (entry : BitVec 64) (hE : ChainEntryOk entry) (m : Memory)
    (hc : FPLean.Spikes.VSum.CodeAt chainBytes entry m) :
    memPool m (addrRangeDom entry 68) ⊢ |==> CodeAtomLoaded chainAtom (chainPl entry) := by
  have hlen : chainBytes.length = 68 := rfl
  rw [← hlen, memPool_range_rx m entry chainBytes (by rw [hlen]; decide) hc]
  refine Entails.trans (sepConj_elim_left _ _) (Entails.trans ?_ (bupd_intro _))
  refine Entails.trans ?_ (sepExists_intro _ chainBytes)
  refine pure_sepConj_intro_left ?_ Entails.rfl
  obtain ⟨h4, h48⟩ := hE
  simp only [codeAtomRealizesSlice, chainPl, Bool.and_eq_true, beq_iff_eq]
  have hl : chainAtom.bytes.length = 68 := rfl
  have ha : chainAtom.align.max 4 = 4 := rfl
  rw [hl, ha]
  refine ⟨⟨⟨⟨⟨rfl, rfl⟩, h4⟩, by simpa using h48⟩, rfl⟩, rfl⟩

theorem frozen_of_chainCode (entry : BitVec 64) (m : Memory)
    (hc : FPLean.Spikes.VSum.CodeAt chainBytes entry m) :
    ∀ a, addrRangeDom entry 68 a = true →
      (m.perm a = some Perm.rx ∨ m.perm a = some Perm.ro) ∧ m.isLazyFree a = false := by
  intro a ha
  simp only [addrRangeDom, decide_eq_true_eq] at ha
  have hlen : chainBytes.length = 68 := rfl
  obtain ⟨hp, hl, _⟩ := hc (a - entry).toNat (by rw [hlen]; exact ha)
  have e : entry + BitVec.ofNat 64 (a - entry).toNat = a := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega
  rw [e] at hp hl
  exact ⟨Or.inl hp, hl⟩

/-! ## The chain -/

/-- Register-level postcondition at `+0x44`: the vector `FADD`'s `v1`, the tail's results and the
    suffix's `s8`. -/
def ChainPost (s0 : State) (base : BitVec 64) (xs : List (BitVec 32)) (p : BitVec 64)
    (pc' : BitVec 64) (rb' : MachineRegs) : Prop :=
  pc' = base + 0x44#64 ∧
  rb'.simd.v1 = FPLean.Spikes.VSum.faddV4SResult (s0.vregs.read 3#5) (s0.vregs.read 1#5) ∧
  rb'.simd.v2 = (tailFold xs 0#32).1.zeroExtend 128 ∧
  rb'.fpsr = s0.fpsr ||| FPLean.Spikes.VSum.faddV4SFlags (s0.vregs.read 3#5) (s0.vregs.read 1#5) |||
    (tailFold xs 0#32).2 ∧
  rb'.pstate = { n := false, z := true, c := true, v := false } ∧
  rb'.x0 = tailX0 xs.length ∧ rb'.x5 = BitVec.ofNat 64 xs.length ∧ rb'.x6 = p ∧
  rb'.sp = s0.sp ∧
  rb'.simd.v8 = evalSimdDupScalar 12#5 (s0.vregs.read 0#5)

/-- **Prefix → SVE tail → ProofLib suffix, one `StepReachesExt` from the prefix entry.** -/
theorem sve_chain {s0 : State} {base p : BitVec 64} {xs : List (BitVec 32)}
    {h_pre h_frame : GroundHeap} {F : SepProp} [SepNoStop F]
    (hrun : s0.status = .Running) (hpc : s0.pc = base) (hvl : s0.sve.vlLen = 0#4)
    (hE : ChainEntryOk base) (hcode : FPLean.Spikes.VSum.CodeAt chainBytes base s0.mem)
    (hgt : BitVec.sle (s0.regs.read 3#5) (s0.regs.read 5#5) = false)
    (hx5 : s0.regs.read 3#5 - s0.regs.read 5#5 = BitVec.ofNat 64 xs.length) (hlen : xs.length ≤ 8)
    (hx6 : prefX6 s0 = p)
    (hd : h_pre.Disjoint h_frame) (hm : (h_pre.union h_frame).Matches s0.mem)
    (hgh : GroundHoldsAt s0 h_pre (ptsTo p .discarded (FPLean.Spikes.Sum.floatBytes xs) ∗ F)) :
    StepReachesExt Program.pureMem (fun sf =>
      ∃ h_post : GroundHeap,
        sf.status = .Running ∧
        ChainPost s0 base xs p sf.pc (MachineRegs.ofState sf) ∧
        h_post.Disjoint h_frame ∧
        (h_post.union h_frame).Matches sf.mem ∧
        GroundHoldsAt sf h_post (CodeAtomLoaded chainAtom (chainPl base) ∗
          (ptsTo p .discarded (FPLean.Spikes.Sum.floatBytes xs) ∗ F))) s0 := by
  have hc := chainCode_of_codeAt hE hcode
  have hdata := tailData_of_ptsTo hgh
  refine StepReachesExt.trans (chain_prefix Program.pureMem s0 base p xs hrun
    (by rw [hpc]; simp [pcAt]) hvl hc hgt hx5 hlen hx6 hdata) ?_
  rintro t ⟨rfl, hpre, _⟩
  obtain ⟨hmem, hos, htp, hex, _, hfpsr, hv1, hv0, hsp⟩ := prefState_frame s0
  obtain ⟨hva, hsig⟩ := FPLean.Spikes.VSum.groundHoldsAt_wf hgh
  refine tail_then_segment (P_reg := fun pc' rb' => ChainPost s0 base xs p pc' rb')
    (R_post := fun _ _ => CodeAtomLoaded chainAtom (chainPl base) ∗
      (ptsTo p .discarded (FPLean.Spikes.Sum.floatBytes xs) ∗ F))
    (frozenDom := addrRangeDom base 68) (ctx := CodeAtomLoaded chainAtom (chainPl base))
    hpre (by rw [hmem]; exact hva) (sigStateInv_congr hos hsig) hd (by rw [hmem]; exact hm)
    (by rw [hmem]; exact frozen_of_chainCode base s0.mem hcode)
    (by rw [hmem]; exact codeAtomLoaded_of_chainCode base hE s0.mem hcode)
    (FPLean.Spikes.VSum.groundHoldsAt_congr hmem hos htp hex hgh) ?_
  intro v3
  have hpc7 : pcAt (pcAt base 9) 7 = (chainPl base).atomAddr chainAtom.id + 0x40#64 := by
    rw [pcAt_pcAt]; simp [pcAt, chainPl]
  refine Reaches.congr_pc hpc7 (Reaches.mono_post ?_ (suffix_seg (chainPl base) _ _))
  intro pc'
  refine sepExists_elim fun rb' => ?_
  refine pure_sepConj_elim_left fun ⟨hpc', hrb⟩ => ?_
  refine Entails.trans ?_ (sepExists_intro _ rb')
  refine pure_sepConj_intro_left ?_ Entails.rfl
  subst hrb
  refine ⟨hpc', ?_, rfl, ?_, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · show (prefState s0).vregs.read 1#5 = _; rw [hv1]
  · show (prefState s0).fpsr ||| _ = _; rw [hfpsr]
  · show (prefState s0).regs.read 5#5 = _; rw [pref_x5, hx5]
  · show (prefState s0).regs.read 6#5 = _; rw [pref_x6, hx6]
  · show (prefState s0).sp = _; rw [hsp]
  · show evalSimdDupScalar 12#5 ((prefState s0).vregs.read 0#5) = _; rw [hv0]

end FPLean.Spikes.SveTail
