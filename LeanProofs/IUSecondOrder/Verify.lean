import LeanProofs.IUSecondOrder.Spec
import LeanProofs.IUSecondOrder.Proof

/-!
# Independent Verification Harness: `2026_06_iu_second_order`

Verifies that `QIMP.IUSecondOrder.target_theorem` and
`QIMP.IUSecondOrder.hypotheses_satisfiable` have definitionally the exact types
locked in `Spec.lean`, and prints all axioms used.
-/

theorem verified_target : QIMP.IUSecondOrder.TargetProp :=
  QIMP.IUSecondOrder.target_theorem

theorem verified_nonvacuity : QIMP.IUSecondOrder.WitnessProp :=
  QIMP.IUSecondOrder.hypotheses_satisfiable

#print axioms verified_target
#print axioms verified_nonvacuity
