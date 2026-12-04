import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Real.Archimedean
import Mathlib.MeasureTheory.Integral.IntervalIntegral
import Mathlib.Order.Filter.AtTopBot
import Mathlib.Topology.Order.Compact

/-!
# Locked Specification: Theorem `thm:geodesic-optimality` (Geodesic Optimality of Adiabatic Preparation)

Formalizes all four analytical claims of Theorem `thm:geodesic-optimality` from
Rosa-Ruiz, Scandi, Alhambra (*Adiabatic theorem for open systems*, Section 3):

Let `b : ℝ → ℝ` denote the continuous instantaneous response-metric speed
`b(s) = √(g_s(ρ̇_s, ρ̇_s)) = ‖ℒ_s^# ρ̇_s‖_{s,F} ≥ 0` on `[0, 1]`, and let `a : ℝ → ℝ → ℝ` denote
the rescaled adiabatic tracking error `a T s = T * ‖σ_T(s) - ρ_s‖_{s,F} ≥ 0`, linked by the
reverse-triangle KMS–Fisher bound from Theorem `thm:db-adiabatic`:
  `|a T s - b s| ≤ Real.exp (-T * lam_star * s / 2) * initNorm + 2 * D_star / (T * lam_star)`
for all `T > T_thresh` and `s ∈ [0, 1]`, where `lam_star > 0`, `D_star ≥ 0`, `initNorm ≥ 0`
(`‖ℒ_0^# ρ̇_0‖_0`), and `T_thresh ≥ 0` (`2 * max h_* 0 / lam_star`).

With path length `length b := ∫ s in (0 : ℝ)..1, b s` (`ℓ(γ)`) and action
`action b := ∫ s in (0 : ℝ)..1, (b s) ^ 2` (`ℰ(γ)`):

1. **Part 1 (`Part1_L1Limit`):** Exact `L¹` limit (without assuming `initNorm = 0`):
   `Filter.Tendsto (fun T => ∫ s in (0 : ℝ)..1, a T s) Filter.atTop (nhds (length b))`.
2. **Part 2 (`Part2_L2Limit`):** Exact `L²` limit (without assuming `initNorm = 0`):
   `Filter.Tendsto (fun T => ∫ s in (0 : ℝ)..1, (a T s) ^ 2) Filter.atTop (nhds (action b))`.
3. **Part 3 (`Part3_UniformSupLimit`):** Exact uniform (`sup`) limit on `[δ, 1]`:
   for every `δ ∈ Set.Ioo (0 : ℝ) 1` (and for `δ = 0` whenever `initNorm = 0`),
   `Filter.Tendsto (fun T => sSup ((a T) '' Set.Icc δ 1)) Filter.atTop (nhds (sSup (b '' Set.Icc δ 1)))`.
4. **Part 4 (`Part4_GeodesicOptimality`):** Geodesic / Cauchy–Schwarz optimality and constant-speed
   equality characterization:
   - `(length b) ^ 2 ≤ action b`, with equality iff `∀ s ∈ Set.Icc (0 : ℝ) 1, b s = length b`;
   - `length b ≤ sSup (b '' Set.Icc (0 : ℝ) 1)`, with equality iff
     `∀ s ∈ Set.Icc (0 : ℝ) 1, b s = length b`.
-/

namespace QIMP.GeodesicOptimality

open intervalIntegral

/-- Adiabatic path length `ℓ(γ) := ∫₀¹ √(g_s(ρ̇_s, ρ̇_s)) ds = ∫₀¹ b(s) ds`. -/
noncomputable def length (b : ℝ → ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, b s

/-- Adiabatic action (energy) `ℰ(γ) := ∫₀¹ g_s(ρ̇_s, ρ̇_s) ds = ∫₀¹ b(s)² ds`. -/
noncomputable def action (b : ℝ → ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, (b s) ^ 2

/-- Shared adiabatic approximation hypothesis bundle inherited from Theorem `thm:db-adiabatic`
via the reverse triangle inequality in the KMS–Fisher norm `‖·‖_{s,F}`:
- `lam_star > 0` (`λ_* := inf_{s ∈ [0,1]} λ_s > 0`),
- `D_star ≥ 0` (`D_* := sup_{s ∈ [0,1]} D_s`),
- `initNorm ≥ 0` (`‖ℒ_0^# ρ̇_0‖_0`),
- `T_thresh ≥ 0` (`2 * max h_* 0 / λ_*`),
- `b` continuous and non-negative on `[0, 1]`,
- for every `T > T_thresh`, `a T` is continuous and non-negative on `[0, 1]` and satisfies
  `|a T s - b s| ≤ exp (-T * lam_star * s / 2) * initNorm + 2 * D_star / (T * lam_star)`. -/
def AdiabaticApproxHyp
    (b : ℝ → ℝ) (a : ℝ → ℝ → ℝ) (lam_star D_star initNorm T_thresh : ℝ) : Prop :=
  0 < lam_star ∧
  0 ≤ D_star ∧
  0 ≤ initNorm ∧
  0 ≤ T_thresh ∧
  ContinuousOn b (Set.Icc (0 : ℝ) 1) ∧
  (∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ b s) ∧
  (∀ T : ℝ, T > T_thresh →
    ContinuousOn (a T) (Set.Icc (0 : ℝ) 1) ∧
    ∀ s ∈ Set.Icc (0 : ℝ) 1,
      0 ≤ a T s ∧
      |a T s - b s| ≤
        Real.exp (-T * lam_star * s / 2) * initNorm + 2 * D_star / (T * lam_star))

/-- Part 1 — Exact `L¹` limit (Theorem `thm:geodesic-optimality`), without assuming `ρ̇_0 = 0`:
`lim_{T → ∞} T ∫₀¹ ‖σ_T(s) - ρ_s‖_{s,F} ds = ℓ(γ)`. -/
def Part1_L1Limit : Prop :=
  ∀ (b : ℝ → ℝ) (a : ℝ → ℝ → ℝ) (lam_star D_star initNorm T_thresh : ℝ),
    AdiabaticApproxHyp b a lam_star D_star initNorm T_thresh →
    Filter.Tendsto (fun T : ℝ => ∫ s in (0 : ℝ)..1, a T s) Filter.atTop (nhds (length b))

/-- Part 2 — Exact `L²` limit (Theorem `thm:geodesic-optimality`), without assuming `ρ̇_0 = 0`:
`lim_{T → ∞} T² ∫₀¹ ‖σ_T(s) - ρ_s‖_{s,F}² ds = ℰ(γ)`. -/
def Part2_L2Limit : Prop :=
  ∀ (b : ℝ → ℝ) (a : ℝ → ℝ → ℝ) (lam_star D_star initNorm T_thresh : ℝ),
    AdiabaticApproxHyp b a lam_star D_star initNorm T_thresh →
    Filter.Tendsto (fun T : ℝ => ∫ s in (0 : ℝ)..1, (a T s) ^ 2) Filter.atTop (nhds (action b))

/-- Part 3 — Exact uniform (`sup`) limit on `[δ, 1]` (Theorem `thm:geodesic-optimality`):
for every `δ ∈ (0, 1)` (without assuming `ρ̇_0 = 0`), and for `δ = 0` whenever `initNorm = 0`
(`ρ̇_0 = 0`),
`lim_{T → ∞} T sup_{s ∈ [δ, 1]} ‖σ_T(s) - ρ_s‖_{s,F} = sup_{s ∈ [δ, 1]} √(g_s(ρ̇_s, ρ̇_s))`. -/
def Part3_UniformSupLimit : Prop :=
  ∀ (b : ℝ → ℝ) (a : ℝ → ℝ → ℝ) (lam_star D_star initNorm T_thresh : ℝ),
    AdiabaticApproxHyp b a lam_star D_star initNorm T_thresh →
    (∀ δ : ℝ, δ ∈ Set.Ioo (0 : ℝ) 1 →
      Filter.Tendsto (fun T : ℝ => sSup ((a T) '' Set.Icc δ 1))
        Filter.atTop (nhds (sSup (b '' Set.Icc δ 1)))) ∧
    (initNorm = 0 →
      Filter.Tendsto (fun T : ℝ => sSup ((a T) '' Set.Icc (0 : ℝ) 1))
        Filter.atTop (nhds (sSup (b '' Set.Icc (0 : ℝ) 1))))

/-- Part 4 — Geodesic / Cauchy–Schwarz optimality and constant-speed equality characterization:
for any continuous non-negative speed `b` on `[0, 1]`,
- `(length b) ^ 2 ≤ action b`, with equality iff `b s = length b` on `[0, 1]`;
- `length b ≤ sSup (b '' Set.Icc (0 : ℝ) 1)`, with equality iff `b s = length b` on `[0, 1]`. -/
def Part4_GeodesicOptimality : Prop :=
  ∀ (b : ℝ → ℝ),
    ContinuousOn b (Set.Icc (0 : ℝ) 1) →
    (∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ b s) →
    (length b) ^ 2 ≤ action b ∧
    ((length b) ^ 2 = action b ↔ ∀ s ∈ Set.Icc (0 : ℝ) 1, b s = length b) ∧
    length b ≤ sSup (b '' Set.Icc (0 : ℝ) 1) ∧
    (length b = sSup (b '' Set.Icc (0 : ℝ) 1) ↔ ∀ s ∈ Set.Icc (0 : ℝ) 1, b s = length b)

/-- Combined locked target proposition for Theorem `thm:geodesic-optimality`
(Parts 1, 2, 3, and 4). -/
def TargetProp : Prop :=
  Part1_L1Limit ∧
  Part2_L2Limit ∧
  Part3_UniformSupLimit ∧
  Part4_GeodesicOptimality

/-- Mandatory non-vacuity witness obligation: exhibits a genuinely non-trivial adiabatic parameter
regime simultaneously inhabiting both the generic non-zero initial transient regime
(`initNorm > 0`, modeling `ρ̇_0 ≠ 0`) and the zero-transient regime (`initNorm = 0`, modeling
`ρ̇_0 = 0`, exercising the `δ = 0` clause of Part 3):
- strictly positive `lam_star > 0`, `D_star > 0`, `initNorm > 0`, and `T_thresh > 0`;
- strictly positive, non-constant continuous speed `b` on `[0, 1]` (e.g., `b s = 1 + s`);
- exact boundary-layer realization `a T s = b s + Real.exp (-T * lam_star * s / 2) * initNorm`
  satisfying `AdiabaticApproxHyp b a lam_star D_star initNorm T_thresh`;
- non-trivial zero-transient realization `a₀` (`a₀ T s ≠ b s`) satisfying
  `AdiabaticApproxHyp b a₀ lam_star D_star 0 T_thresh`. -/
def WitnessProp : Prop :=
  ∃ (b : ℝ → ℝ) (a a₀ : ℝ → ℝ → ℝ) (lam_star D_star initNorm T_thresh : ℝ),
    0 < lam_star ∧
    0 < D_star ∧
    0 < initNorm ∧
    0 < T_thresh ∧
    AdiabaticApproxHyp b a lam_star D_star initNorm T_thresh ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < b s) ∧
    (∃ s₁ ∈ Set.Icc (0 : ℝ) 1, ∃ s₂ ∈ Set.Icc (0 : ℝ) 1, b s₁ ≠ b s₂) ∧
    (∀ T : ℝ, T > T_thresh → ∀ s ∈ Set.Icc (0 : ℝ) 1,
      a T s = b s + Real.exp (-T * lam_star * s / 2) * initNorm) ∧
    AdiabaticApproxHyp b a₀ lam_star D_star 0 T_thresh ∧
    (∀ T : ℝ, T > T_thresh → ∀ s ∈ Set.Icc (0 : ℝ) 1, a₀ T s ≠ b s)

end QIMP.GeodesicOptimality
