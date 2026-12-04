import LeanProofs.PseudospectrumStability.Spec
import LeanProofs.PseudospectrumStability.Lemmas.Part1
import LeanProofs.PseudospectrumStability.Lemmas.Part2
import LeanProofs.PseudospectrumStability.Lemmas.Part3
import LeanProofs.PseudospectrumStability.Lemmas.Witness

/-!
# Complete Formal Proof: Proposition `prop:ps-stability` (`2026_11_ps_stability`)

Assembles the unconditional Tier 1 formal proof of `TargetProp` (Items 1, 2, and 3)
and the concrete non-vacuity witness `WitnessProp` from modular lemmas:
- `Lemmas/TraceNorm.lean`: `opNormMat`, `traceNorm`, spectral formula, Jordan decomposition,
  `opNormTrace`, `opNormTraceSa`, and `depolarizingGKSL` GKSL representation & norm bound.
- `Lemmas/Part1.lean`: Exact distance to singularity (`Part1_DistanceToSingularity`).
- `Lemmas/Part2.lean`: Non-perturbative stability ball (`Part2_StabilityBall`).
- `Lemmas/Part3.lean`: Exact equivalence with physical GKSL susceptibility (`Part3_GKSLSusceptibility`).
- `Lemmas/Witness.lean`: Concrete `d = 2` thermal amplitude-damping witness (`WitnessProp`).
-/

namespace QIMP.PseudospectrumStability

theorem target_theorem : TargetProp :=
  ⟨part1_distance_to_singularity, part2_stability_ball, part3_gksl_susceptibility⟩

theorem hypotheses_satisfiable : WitnessProp :=
  witness_satisfiable

end QIMP.PseudospectrumStability
