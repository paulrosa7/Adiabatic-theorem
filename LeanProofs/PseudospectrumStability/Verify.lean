import LeanProofs.PseudospectrumStability.Spec
import LeanProofs.PseudospectrumStability.Proof

/-!
# Independent Verification Harness: `2026_11_ps_stability`

Verifies that `QIMP.PseudospectrumStability.target_theorem` and
`QIMP.PseudospectrumStability.hypotheses_satisfiable` have definitionally the exact types
locked in `Spec.lean`, and prints all axioms used.
-/

theorem verified_target : QIMP.PseudospectrumStability.TargetProp :=
  QIMP.PseudospectrumStability.target_theorem

theorem verified_nonvacuity : QIMP.PseudospectrumStability.WitnessProp :=
  QIMP.PseudospectrumStability.hypotheses_satisfiable

#print axioms verified_target
#print axioms verified_nonvacuity
