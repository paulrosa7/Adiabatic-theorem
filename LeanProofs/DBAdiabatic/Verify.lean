import LeanProofs.DBAdiabatic.Spec
import LeanProofs.DBAdiabatic.Proof

/-!
# Independent Verification Harness: `2026_02_db_adiabatic`

Verifies that `QIMP.DBAdiabatic.target_theorem` and `QIMP.DBAdiabatic.hypotheses_satisfiable`
have definitionally the exact types locked in `Spec.lean`, and prints all axioms used.
-/

theorem verified_target : QIMP.DBAdiabatic.TargetProp :=
  QIMP.DBAdiabatic.target_theorem

theorem verified_nonvacuity : QIMP.DBAdiabatic.WitnessProp :=
  QIMP.DBAdiabatic.hypotheses_satisfiable

#print axioms verified_target
#print axioms verified_nonvacuity
