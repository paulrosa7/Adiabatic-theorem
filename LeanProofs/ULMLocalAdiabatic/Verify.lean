import LeanProofs.ULMLocalAdiabatic.Spec
import LeanProofs.ULMLocalAdiabatic.Proof

/-!
# Independent Verification Harness: `2026_09_ulm_local_adiabatic`

Verifies that `QIMP.ULMLocalAdiabatic.target_theorem` and
`QIMP.ULMLocalAdiabatic.hypotheses_satisfiable` have definitionally the exact types
locked in `Spec.lean`, and prints all axioms used.
-/

theorem verified_target : QIMP.ULMLocalAdiabatic.TargetProp :=
  QIMP.ULMLocalAdiabatic.target_theorem

theorem verified_nonvacuity : QIMP.ULMLocalAdiabatic.WitnessProp :=
  QIMP.ULMLocalAdiabatic.hypotheses_satisfiable

#print axioms verified_target
#print axioms verified_nonvacuity
