import Mathlib.MeasureTheory.Integral.IntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Locked Specification: Proposition `prop:iu-drazin` & Theorem `thm:iu-unconditional`

Formalizes the sharp split-integral bounds under Global Infinitesimal Uniformity (IU)
from Rosa-Ruiz, Scandi, Alhambra (*Adiabatic theorem for open systems*, Section 5):

1. **Proposition `prop:iu-drazin` (First-Order IU Integral Bound):**
   For `B_N > 0`, `C_N ≥ B_N`, `λ > 0`, any continuous `g : ℝ → ℝ` with
   `0 ≤ g t ≤ min B_N (C_N * Real.exp (-λ * t))` for all `t ≥ 0`, and any `M ≥ 0`:
   `∫ t in (0 : ℝ)..M, g t ≤ (B_N / λ) * (1 + Real.log (C_N / B_N))`.

2. **Theorem `thm:iu-unconditional` (Unconditional Global IU $O(1/T)$ Adiabatic Bound):**
   For `B_N > 0`, `C_N ≥ B_N`, `λ > 0`, `L_N ≥ 0`, `T > 0`, `s ∈ Set.Icc (0 : ℝ) 1`,
   any `M ≥ 0`, and any `err ≥ 0` satisfying the Duhamel-comparison estimate
   `err ≤ (1 / T) * (∫ τ in (0 : ℝ)..(T * s), iuEnvelope B_N C_N λ τ) +
          (s * L_N / T) * (∫ τ in (0 : ℝ)..M, τ * iuEnvelope B_N C_N λ τ)`,
   we have:
   `err ≤ (B_N / (λ * T)) * (1 + Real.log (C_N / B_N)) +
          (s * L_N * B_N / (λ ^ 2 * T)) *
            (1 + Real.log (C_N / B_N) + (1 / 2) * (Real.log (C_N / B_N)) ^ 2)`.
-/

namespace QIMP.IUAdiabatic

open intervalIntegral

/-- Pointwise Global Infinitesimal Uniformity (IU) envelope `t ↦ min B_N (C_N * exp (-λ * t))`,
combining CPTP contractivity (`≤ B_N`) with exponential IU decay (`≤ C_N * exp (-λ * t)`). -/
noncomputable def iuEnvelope (B_N C_N lam t : ℝ) : ℝ :=
  min B_N (C_N * Real.exp (-lam * t))

/-- Proposition `prop:iu-drazin`: First-order IU integral bound over every finite horizon `[0, M]`
(equivalently bounding the improper integral `∫₀^∞ g(t) dt` for non-negative `g`). -/
def PropIUDrazin : Prop :=
  ∀ (B_N C_N lam M : ℝ) (g : ℝ → ℝ),
    0 < B_N →
    B_N ≤ C_N →
    0 < lam →
    0 ≤ M →
    Continuous g →
    (∀ t : ℝ, 0 ≤ t → 0 ≤ g t ∧ g t ≤ iuEnvelope B_N C_N lam t) →
    (∫ t in (0 : ℝ)..M, g t) ≤ (B_N / lam) * (1 + Real.log (C_N / B_N))

/-- Theorem `thm:iu-unconditional`: Unconditional Global IU `O(1/T)` adiabatic tracking bound
obtained from the Duhamel-comparison estimate via splitting both integrals at
`t_* = lam⁻¹ * log (C_N / B_N)`. -/
def ThmIUUnconditional : Prop :=
  ∀ (B_N C_N lam L_N T s M err : ℝ),
    0 < B_N →
    B_N ≤ C_N →
    0 < lam →
    0 ≤ L_N →
    0 < T →
    s ∈ Set.Icc (0 : ℝ) 1 →
    0 ≤ M →
    0 ≤ err →
    err ≤ (1 / T) * (∫ τ in (0 : ℝ)..(T * s), iuEnvelope B_N C_N lam τ) +
          (s * L_N / T) * (∫ τ in (0 : ℝ)..M, τ * iuEnvelope B_N C_N lam τ) →
    err ≤ (B_N / (lam * T)) * (1 + Real.log (C_N / B_N)) +
          (s * L_N * B_N / (lam ^ 2 * T)) *
            (1 + Real.log (C_N / B_N) + (1 / 2) * (Real.log (C_N / B_N)) ^ 2)

/-- Combined locked target proposition: Proposition `prop:iu-drazin` ∧ Theorem `thm:iu-unconditional`. -/
def TargetProp : Prop :=
  PropIUDrazin ∧ ThmIUUnconditional

/-- Mandatory non-vacuity witness obligation: exhibits a genuinely non-trivial IU parameter regime
with strict inequality `B_N < C_N` (so crossover time `t_* = lam⁻¹ * log(C_N / B_N) > 0`,
exercising both regimes of `min B_N (C_N * exp (-lam * t))`), `L_N > 0`, `T > 0`, `s = 1`,
`M > t_*`, a continuous `g` achieving the envelope, and a positive `err > 0` satisfying the
Duhamel-comparison hypothesis. -/
def WitnessProp : Prop :=
  ∃ (B_N C_N lam L_N T s M err : ℝ) (g : ℝ → ℝ),
    0 < B_N ∧
    B_N < C_N ∧
    0 < lam ∧
    0 < L_N ∧
    0 < T ∧
    s = 1 ∧
    s ∈ Set.Icc (0 : ℝ) 1 ∧
    0 < M ∧
    Real.log (C_N / B_N) / lam < M ∧
    0 < err ∧
    Continuous g ∧
    (∀ t : ℝ, 0 ≤ t → 0 ≤ g t ∧ g t ≤ iuEnvelope B_N C_N lam t) ∧
    err ≤ (1 / T) * (∫ τ in (0 : ℝ)..(T * s), iuEnvelope B_N C_N lam τ) +
          (s * L_N / T) * (∫ τ in (0 : ℝ)..M, τ * iuEnvelope B_N C_N lam τ)

end QIMP.IUAdiabatic
