import LeanProofs.PseudospectrumAdiabatic.Spec
import LeanProofs.PseudospectrumAdiabatic.Proof

/-!
# Independent Verification Harness: `2026_12_ps_non_normal_adiabatic`

Verifies that `QIMP.PseudospectrumAdiabatic.target_theorem` and
`QIMP.PseudospectrumAdiabatic.hypotheses_satisfiable` have definitionally the exact types
locked in `Spec.lean`, and prints all axioms used.
-/

theorem verified_target : QIMP.PseudospectrumAdiabatic.TargetProp :=
  QIMP.PseudospectrumAdiabatic.target_theorem

theorem verified_nonvacuity : QIMP.PseudospectrumAdiabatic.WitnessProp :=
  QIMP.PseudospectrumAdiabatic.hypotheses_satisfiable

#print axioms verified_target
#print axioms verified_nonvacuity
