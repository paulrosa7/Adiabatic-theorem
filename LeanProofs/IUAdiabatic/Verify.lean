import LeanProofs.IUAdiabatic.Spec
import LeanProofs.IUAdiabatic.Proof

/-!
# Independent Verification Harness: `2026_iu_adiabatic`

Verifies that `QIMP.IUAdiabatic.target_theorem` and `QIMP.IUAdiabatic.hypotheses_satisfiable`
have definitionally the exact types locked in `Spec.lean`, and prints all axioms used.
-/

theorem verified_target : QIMP.IUAdiabatic.TargetProp :=
  QIMP.IUAdiabatic.target_theorem

theorem verified_nonvacuity : QIMP.IUAdiabatic.WitnessProp :=
  QIMP.IUAdiabatic.hypotheses_satisfiable

#print axioms verified_target
#print axioms verified_nonvacuity
