import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Analysis.NormedSpace.OperatorNorm.Basic
import Mathlib.Analysis.NormedSpace.OperatorNorm.Prod
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral
import Mathlib.Data.Real.Sqrt

/-!
# Locked Specification: Theorem `thm:db-adiabatic` (Exact Adiabatic Bounds under KMS Detailed Balance)

Formalizes the three core analytical pillars of Theorem `thm:db-adiabatic` from
Rosa-Ruiz, Scandi, Alhambra (*Adiabatic theorem for open systems*, Section 3):

1. **Part A (`PartADrazinBound`) — Exact Drazin-derivative `D_s` bound (factor of 3):**
   In any real normed space `E` (representing the traceless operator subspace equipped with
   the instantaneous KMS–Fisher norm `‖·‖_{s,F}`) with bounded linear operators
   `Lsharp, dL : E →L[ℝ] E`, if `0 < lam_s`, `‖Lsharp‖ ≤ 1 / lam_s`, and
   `‖drho‖ ≤ (1 / lam_s) * ‖dL_rho‖`, then:
   - `‖Lsharp drho‖ ≤ ‖dL_rho‖ / lam_s ^ 2`, and
   - `‖-(Lsharp (Lsharp ddL_rho)) - 2 • Lsharp (Lsharp (dL drho)) - Lsharp (dL (Lsharp drho))‖
       ≤ ‖ddL_rho‖ / lam_s ^ 2 + 3 * ‖dL‖ * ‖dL_rho‖ / lam_s ^ 3`.

2. **Part B (`PartBGronwallContraction`) — Differential Grönwall moving-norm contraction
   (Eq. `eq:fisherNormEvolution`):**
   For `r ≤ s` and `φ, φ' : ℝ → ℝ` representing `u ↦ ‖U_T(u, r) X‖_{u,F}^2` with
   `ContinuousOn φ (Set.Icc r s)`, `0 ≤ φ u` on `[r, s]`, `HasDerivAt φ (φ' u) u` and
   `φ' u ≤ -2 * (T * lam_star - h_star) * φ u` on `(r, s)`:
   - `φ s ≤ Real.exp (-2 * (T * lam_star - h_star) * (s - r)) * φ r`, and
   - `Real.sqrt (φ s) ≤ Real.exp (-(T * lam_star - h_star) * (s - r)) * Real.sqrt (φ r)`.

3. **Part C (`PartCItem1`, `PartCItem2Remainder`, `PartCItem2Transient`, `PartCDrivenRelaxation`)
   — Theorem `thm:db-adiabatic` Items 1 & 2 and Eq. `eq:dbDrivenRelaxation`:**
   - **Item 1:** Unconditional `O(1/T)` bound for every `T > 0` and `s ∈ [0, 1]`.
   - **Item 2 (Remainder):** Exact exponentially-damped remainder bound for `T * lam_star > h_star`,
     and explicit `2 * D_star / (T ^ 2 * lam_star)` bound when `T * lam_star ≥ 2 * max h_star 0`.
   - **Item 2 (Transient):** Exponential decay of the initial-boundary transient term from the
     moving-norm differential inequality on `[0, s]`, plus half-gap rate decay under threshold.
   - **Eq. `eq:dbDrivenRelaxation`:** Pointwise relaxation-rate comparison
     `D_star * exp (-(T * lam_star - h_star) * (s - r)) ≤ D_star * exp (-lam_star * T * (s - r) / 2)`
     for all `0 ≤ r ≤ s ≤ 1` whenever `T * lam_star ≥ 2 * max h_star 0`.
-/

namespace QIMP.DBAdiabatic

open intervalIntegral

/-- Exact algebraic identity for `∂_s (L_s^# ρ̇_s)` on the traceless subspace:
`∂_s (L_s^# ρ̇_s) = -(L_s^#)^2 L̈_s(ρ_s) - 2 (L_s^#)^2 L̇_s(ρ̇_s) - L_s^# L̇_s(L_s^# ρ̇_s)`. -/
def drazinDerivTerm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Lsharp dL : E →L[ℝ] E) (ddL_rho drho : E) : E :=
  -(Lsharp (Lsharp ddL_rho)) - (2 : ℝ) • Lsharp (Lsharp (dL drho)) - Lsharp (dL (Lsharp drho))

/-- Instantaneous second-order Drazin-derivative norm bound `D_s` from Theorem `thm:db-adiabatic`:
`D_s = ‖L̈_s(ρ_s)‖_s / λ_s^2 + 3 * ‖L̇_s|_{Tr=0}‖_{s→s} * ‖L̇_s(ρ_s)‖_s / λ_s^3`. -/
noncomputable def dBound (ddL_rho_norm dL_op_norm dL_rho_norm lam_s : ℝ) : ℝ :=
  ddL_rho_norm / lam_s ^ 2 + 3 * dL_op_norm * dL_rho_norm / lam_s ^ 3

/-- Part A — Exact Drazin-derivative `D_s` bound (factor of 3) and first-order response bound
in any real normed space `E` with bounded linear operators `Lsharp, dL : E →L[ℝ] E`. -/
def PartADrazinBound : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Lsharp dL : E →L[ℝ] E) (dL_rho ddL_rho drho : E) (lam_s : ℝ),
    0 < lam_s →
    ‖Lsharp‖ ≤ 1 / lam_s →
    ‖drho‖ ≤ (1 / lam_s) * ‖dL_rho‖ →
    ‖Lsharp drho‖ ≤ ‖dL_rho‖ / lam_s ^ 2 ∧
    ‖drazinDerivTerm Lsharp dL ddL_rho drho‖ ≤ dBound ‖ddL_rho‖ ‖dL‖ ‖dL_rho‖ lam_s

/-- Part B — Differential Grönwall moving-norm contraction (Eq. `eq:fisherNormEvolution`):
for `φ : ℝ → ℝ` modeling `u ↦ ‖U_T(u, r) X‖_{u,F}^2`, establishes exponential decay of both
`φ` and `Real.sqrt ∘ φ` under the moving-norm differential inequality on `(r, s)`. -/
def PartBGronwallContraction : Prop :=
  ∀ (T lam_star h_star r s : ℝ) (φ φ' : ℝ → ℝ),
    r ≤ s →
    ContinuousOn φ (Set.Icc r s) →
    (∀ u ∈ Set.Icc r s, 0 ≤ φ u) →
    (∀ u ∈ Set.Ioo r s, HasDerivAt φ (φ' u) u) →
    (∀ u ∈ Set.Ioo r s, φ' u ≤ -2 * (T * lam_star - h_star) * φ u) →
    φ s ≤ Real.exp (-2 * (T * lam_star - h_star) * (s - r)) * φ r ∧
    Real.sqrt (φ s) ≤ Real.exp (-(T * lam_star - h_star) * (s - r)) * Real.sqrt (φ r)

/-- Part C, Item 1 — Theorem `thm:db-adiabatic` (1): Exact `O(1/T)` adiabatic tracking bound
for every `T > 0` and `s ∈ [0, 1]`. -/
def PartCItem1 : Prop :=
  ∀ (T s lam_s lam_0 dL_rho_s dL_rho_0 resp_s resp_0 err₁ : ℝ) (g D : ℝ → ℝ),
    0 < T →
    s ∈ Set.Icc (0 : ℝ) 1 →
    0 < lam_s →
    0 < lam_0 →
    0 ≤ dL_rho_s →
    0 ≤ dL_rho_0 →
    resp_s ≤ dL_rho_s / lam_s ^ 2 →
    resp_0 ≤ dL_rho_0 / lam_0 ^ 2 →
    ContinuousOn g (Set.Icc (0 : ℝ) 1) →
    ContinuousOn D (Set.Icc (0 : ℝ) 1) →
    (∀ r ∈ Set.Icc (0 : ℝ) s, 0 ≤ g r ∧ g r ≤ D r) →
    err₁ ≤ (1 / T) * (resp_s + resp_0 + ∫ r in (0 : ℝ)..s, g r) →
    err₁ ≤ (1 / T) * (dL_rho_s / lam_s ^ 2 + dL_rho_0 / lam_0 ^ 2 + ∫ r in (0 : ℝ)..s, D r)

/-- Part C, Item 2 (Remainder) — Theorem `thm:db-adiabatic` (2): Exact integrated remainder
bound for `T * lam_star > h_star` and explicit `O(1 / (T^2 * lam_star))` threshold bound
whenever `T * lam_star ≥ 2 * max h_star 0`. -/
def PartCItem2Remainder : Prop :=
  ∀ (T lam_star h_star D_star s rem : ℝ),
    0 < T →
    0 < lam_star →
    h_star < T * lam_star →
    0 ≤ D_star →
    s ∈ Set.Icc (0 : ℝ) 1 →
    rem ≤ (1 / T) * ∫ r in (0 : ℝ)..s, D_star * Real.exp (-(T * lam_star - h_star) * (s - r)) →
    rem ≤ (D_star / T) *
            ((1 - Real.exp (-(T * lam_star - h_star) * s)) / (T * lam_star - h_star)) ∧
    (2 * max h_star 0 ≤ T * lam_star → rem ≤ (2 * D_star) / (T ^ 2 * lam_star))

/-- Part C, Item 2 (Transient) — Theorem `thm:db-adiabatic` (2): Exponential decay of the
initial-boundary transient `‖(1/T) U_T(s, 0) L_0^# ρ̇_0‖_1` from the moving-norm differential
inequality on `[0, s]`, together with the half-gap rate bound under `T * lam_star ≥ 2 * max h_star 0`. -/
def PartCItem2Transient : Prop :=
  ∀ (T lam_star h_star s trans : ℝ) (φ₀ φ₀' : ℝ → ℝ),
    0 < T →
    0 < lam_star →
    h_star < T * lam_star →
    s ∈ Set.Icc (0 : ℝ) 1 →
    ContinuousOn φ₀ (Set.Icc (0 : ℝ) s) →
    (∀ u ∈ Set.Icc (0 : ℝ) s, 0 ≤ φ₀ u) →
    (∀ u ∈ Set.Ioo (0 : ℝ) s, HasDerivAt φ₀ (φ₀' u) u) →
    (∀ u ∈ Set.Ioo (0 : ℝ) s, φ₀' u ≤ -2 * (T * lam_star - h_star) * φ₀ u) →
    trans ≤ (1 / T) * Real.sqrt (φ₀ s) →
    trans ≤ (Real.exp (-(T * lam_star - h_star) * s) / T) * Real.sqrt (φ₀ 0) ∧
    (2 * max h_star 0 ≤ T * lam_star →
      trans ≤ (Real.exp (-lam_star * T * s / 2) / T) * Real.sqrt (φ₀ 0))

/-- Part C, Eq. `eq:dbDrivenRelaxation` — Driven relaxation kernel comparison: whenever
`T * lam_star ≥ 2 * max h_star 0`, the moving-norm contraction factor is controlled uniformly
by the half-gap rate `-lam_star * T / 2` for all `0 ≤ r ≤ s ≤ 1`. -/
def PartCDrivenRelaxation : Prop :=
  ∀ (T lam_star h_star D_star r s : ℝ),
    0 < T →
    0 < lam_star →
    2 * max h_star 0 ≤ T * lam_star →
    0 ≤ D_star →
    0 ≤ r →
    r ≤ s →
    s ≤ 1 →
    D_star * Real.exp (-(T * lam_star - h_star) * (s - r)) ≤
      D_star * Real.exp (-lam_star * T * (s - r) / 2)

/-- Combined locked target proposition for Theorem `thm:db-adiabatic` (Parts A, B, and C). -/
def TargetProp : Prop :=
  PartADrazinBound ∧
  PartBGronwallContraction ∧
  PartCItem1 ∧
  PartCItem2Remainder ∧
  PartCItem2Transient ∧
  PartCDrivenRelaxation

/-- Mandatory non-vacuity witness obligation: exhibits a single coherent, genuinely non-trivial
quantum-adiabatic parameter regime simultaneously inhabiting all hypotheses of Parts A, B, and C:
- strictly positive norm-growth rate `h_* > 0`, spectral gap `λ_* > 0`, threshold
  `T * λ_* ≥ 2 * max h_* 0 > 0`, and `D_* > 0`;
- non-zero, non-commuting bounded linear operators `Lsharp, dL` on the 2D real normed space
  `ℝ × ℝ` (modeling a 2D traceless operator subspace) satisfying `‖Lsharp‖ ≤ 1 / λ_*` and
  `drho = -Lsharp dL_rho`, where all three terms of `drazinDerivTerm` are strictly positive;
- concrete moving-norm exponential solution `φ(u) = exp (-2 * (T * λ_* - h_*) * (u - r))` on
  `[r, s] = [0, 1]`;
- strictly positive `err₁, rem, trans > 0` satisfying the Part C integral/transient hypotheses. -/
def WitnessProp : Prop :=
  ∃ (T lam_star h_star D_star r s err₁ rem trans : ℝ)
    (Lsharp dL : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))
    (dL_rho ddL_rho drho : ℝ × ℝ)
    (φ φ' g D : ℝ → ℝ),
    0 < T ∧
    0 < lam_star ∧
    0 < h_star ∧
    h_star < T * lam_star ∧
    2 * max h_star 0 ≤ T * lam_star ∧
    0 < D_star ∧
    D_star = dBound ‖ddL_rho‖ ‖dL‖ ‖dL_rho‖ lam_star ∧
    r = 0 ∧
    s = 1 ∧
    s ∈ Set.Icc (0 : ℝ) 1 ∧
    -- Part A non-trivial 2D operator witness:
    Lsharp ≠ 0 ∧
    dL ≠ 0 ∧
    Lsharp.comp dL ≠ dL.comp Lsharp ∧
    ‖Lsharp‖ ≤ 1 / lam_star ∧
    drho = -Lsharp dL_rho ∧
    ‖drho‖ ≤ (1 / lam_star) * ‖dL_rho‖ ∧
    0 < ‖Lsharp (Lsharp ddL_rho)‖ ∧
    0 < ‖(2 : ℝ) • Lsharp (Lsharp (dL drho))‖ ∧
    0 < ‖Lsharp (dL (Lsharp drho))‖ ∧
    0 < ‖drazinDerivTerm Lsharp dL ddL_rho drho‖ ∧
    -- Part B concrete exponential solution witness:
    (∀ u : ℝ, φ u = Real.exp (-2 * (T * lam_star - h_star) * (u - r))) ∧
    ContinuousOn φ (Set.Icc r s) ∧
    (∀ u ∈ Set.Icc r s, 0 ≤ φ u) ∧
    (∀ u ∈ Set.Ioo r s, HasDerivAt φ (φ' u) u) ∧
    (∀ u ∈ Set.Ioo r s, φ' u ≤ -2 * (T * lam_star - h_star) * φ u) ∧
    -- Part C Item 1 witness:
    ContinuousOn g (Set.Icc (0 : ℝ) 1) ∧
    ContinuousOn D (Set.Icc (0 : ℝ) 1) ∧
    (∀ u ∈ Set.Icc (0 : ℝ) s, 0 ≤ g u ∧ g u ≤ D u) ∧
    ‖Lsharp drho‖ ≤ ‖dL_rho‖ / lam_star ^ 2 ∧
    0 < err₁ ∧
    err₁ ≤ (1 / T) * (‖Lsharp drho‖ + ‖Lsharp drho‖ + ∫ u in (0 : ℝ)..s, g u) ∧
    -- Part C Item 2 Remainder & Transient witness:
    0 < rem ∧
    rem ≤ (1 / T) * ∫ u in (0 : ℝ)..s, D_star * Real.exp (-(T * lam_star - h_star) * (s - u)) ∧
    0 < trans ∧
    trans ≤ (1 / T) * Real.sqrt (φ s)

end QIMP.DBAdiabatic
