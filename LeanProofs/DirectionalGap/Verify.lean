import LeanProofs.DirectionalGap.Spec
import LeanProofs.DirectionalGap.Proof

/-!
# Independent Verification Harness: `2026_04_directional_gap`

Verifies that `QIMP.DirectionalGap.target_theorem` and `QIMP.DirectionalGap.hypotheses_satisfiable`
have definitionally the exact types locked in `Spec.lean`, and prints all axioms used.
-/

theorem verified_target : QIMP.DirectionalGap.TargetProp :=
  QIMP.DirectionalGap.target_theorem

theorem verified_nonvacuity : QIMP.DirectionalGap.WitnessProp :=
  QIMP.DirectionalGap.hypotheses_satisfiable

#print axioms verified_target
#print axioms verified_nonvacuity
