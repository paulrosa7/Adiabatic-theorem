import LeanProofs.GeodesicOptimality.Spec
import LeanProofs.GeodesicOptimality.Proof

/-!
# Independent Verification Harness: `2026_03_geodesic_optimality`

Verifies that `QIMP.GeodesicOptimality.target_theorem` and
`QIMP.GeodesicOptimality.hypotheses_satisfiable` have definitionally the exact types
locked in `Spec.lean`, and prints all axioms used.
-/

theorem verified_target : QIMP.GeodesicOptimality.TargetProp :=
  QIMP.GeodesicOptimality.target_theorem

theorem verified_nonvacuity : QIMP.GeodesicOptimality.WitnessProp :=
  QIMP.GeodesicOptimality.hypotheses_satisfiable

#print axioms verified_target
#print axioms verified_nonvacuity
