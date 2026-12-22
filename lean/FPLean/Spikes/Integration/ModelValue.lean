-- STATUS: EVIDENCE (not an approved statement)
import FPLean.Spikes.Integration.Compose
import FPLean.Spikes.Cascade.Model

/-!
# Integration skeleton: the value half of the model equality (untrusted, proved)

`rmain_eq`: the region chain's result `Rmain E` is the T1 model's `accSum .neonWheel o n x`
(`n ≥ 4`): `innerTree` is `vecInnerSum` there, whose `let` chain is the chain the regions compute
(`multiRowSum` = `combine` of the leftover-filled level 0 and `blocks`; `⌊⌊n/4⌋/8⌋ = ⌊n/32⌋`).
-/

set_option autoImplicit false

namespace FPLean.Spikes.Integration

open FPLean.TorchSum FPLean.Spikes.Cascade

theorem rmain_eq (E : Env) (hv : E.Valid) : Rmain E = accSum .neonWheel E.o E.n E.x := by
  have h4 : ¬ E.n < 4 := by have := hv.1; omega
  have hm : E.n / 4 / 8 = E.m := by simp only [Env.m, Nat.div_div_eq_div_mul]
  have hl0 : (blocks 32 (levelPower E.m) ⟨zeros 32, zeros 32, zeros 32, zeros 32⟩ 0
      (E.m / 2 ^ levelPower E.m)).l0 = zeros 32 := blocks_l0 _ _ _ rfl _ _
  simp only [Rmain, Rleft, Rvt, Rfold, ps1, l0L, faT, accSum, innerTree]
  simp only [show ¬ E.n < Variant.neonWheel.lanes from h4, ↓reduceIte]
  simp only [vecInnerSum, multiRowSum, Variant.neonWheel, Variant.neon]
  simp only [hm, hl0]
  have h8 : 8 * E.m = E.m * 8 := Nat.mul_comm _ _
  have e1 : 4 * (E.m * 8 + 2 * ((E.n / 4 - E.m * 8) / 2)) =
      (E.m * 8 + (E.n / 4 - E.m * 8) / 2 * 2) * 4 := by ring
  simp only [hsum, combine, Env.iv, Env.nT, Env.q, Env.nb, Env.S, Env.lp, lv0, h8, e1]
  rfl

end FPLean.Spikes.Integration
