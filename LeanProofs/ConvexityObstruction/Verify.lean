import LeanProofs.ConvexityObstruction.Spec
import LeanProofs.ConvexityObstruction.Proof

/-!
# Independent Verification Harness: `2026_10_convexity_obstruction`

Verifies that `QIMP.ConvexityObstruction.target_theorem` and
`QIMP.ConvexityObstruction.hypotheses_satisfiable` have definitionally the exact types
locked in `Spec.lean`, and prints all axioms used.
-/

theorem verified_target : QIMP.ConvexityObstruction.TargetProp :=
  QIMP.ConvexityObstruction.target_theorem

theorem verified_nonvacuity : QIMP.ConvexityObstruction.WitnessProp :=
  QIMP.ConvexityObstruction.hypotheses_satisfiable

#print axioms verified_target
#print axioms verified_nonvacuity
