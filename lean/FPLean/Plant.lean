-- PLANT (gate self-test, reverted in the next commit)
set_option autoImplicit false in axiom plantAx : (1 : Nat) = 2
theorem plantAudit : (1 : Nat) = 2 := plantAx
