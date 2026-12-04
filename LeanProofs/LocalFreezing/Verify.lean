import LeanProofs.LocalFreezing.Spec
import LeanProofs.LocalFreezing.Proof

/-!
# Independent Verification Harness: `2026_08_local_freezing`

Verifies that `QIMP.LocalFreezing.target_theorem` and
`QIMP.LocalFreezing.hypotheses_satisfiable` have definitionally the exact types
locked in `Spec.lean`, and prints all axioms used.
-/

theorem verified_target : QIMP.LocalFreezing.TargetProp :=
  QIMP.LocalFreezing.target_theorem

theorem verified_nonvacuity : QIMP.LocalFreezing.WitnessProp :=
  QIMP.LocalFreezing.hypotheses_satisfiable

#print axioms verified_target
#print axioms verified_nonvacuity
