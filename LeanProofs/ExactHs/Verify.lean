import LeanProofs.ExactHs.Spec
import LeanProofs.ExactHs.Proof

/-!
# Independent Verification Harness: `2026_01_exact_hs`

Verifies that `QIMP.ExactHs.target_theorem` and `QIMP.ExactHs.hypotheses_satisfiable`
have definitionally the exact types locked in `Spec.lean`, and prints all axioms used.
-/

theorem verified_target : QIMP.ExactHs.TargetProp :=
  QIMP.ExactHs.target_theorem

theorem verified_nonvacuity : QIMP.ExactHs.WitnessProp :=
  QIMP.ExactHs.hypotheses_satisfiable

#print axioms verified_target
#print axioms verified_nonvacuity
