import Mathlib.MeasureTheory.Integral.IntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Locked Specification: Proposition `prop:liu-second-order` & Theorem `thm:iu-second-order`
(Local & Global `O(1/T^2)` Expansion under LIU/IU + `L^1` Driven-Relaxation Envelope)

Formalizes all three analytical parts of Proposition `prop:liu-second-order`,
Theorem `thm:iu-second-order`, and the Scenario 1 detailed-balance bridge
(`eq:dbDrivenRelaxation`) from Rosa-Ruiz, Scandi, Alhambra
(*Adiabatic theorem for open systems*, Section 5):

1. **Part 1 (`CoreRemainderLemma`) — Core `O(1/T^2)` change-of-variables remainder lemma:**
   For any `T > 0`, `s ∈ [0, 1]`, and nonnegative integrable envelope `k : ℝ → ℝ` on `[0, ∞)`
   (`MeasureTheory.IntegrableOn k (Set.Ici (0 : ℝ))` and `∀ t ≥ 0, 0 ≤ k t`):
   `(1 / T) * (∫ r in (0 : ℝ)..s, k (T * (s - r))) ≤ (∫ t in Set.Ici (0 : ℝ), k t) / T ^ 2`.

2. **Part 2 (`PropLIUSecondOrder`) — Proposition `prop:liu-second-order` (Local `O(1/T^2)` under LIU):**
   Given `C_A > 0`, `lam > 0`, `T > 0`, `s ∈ [0, 1]`, `opNorm ≥ 0`, nonnegative local error
   quantities `remErr, firstOrderErr, totalErr ≥ 0`, and nonnegative integrable `k` on `[0, ∞)` with
   - `remErr ≤ (opNorm / T) * (∫ r in (0 : ℝ)..s, k (T * (s - r)))`,
   - `firstOrderErr ≤ (C_A / (lam * T)) * opNorm`,
   - `totalErr ≤ firstOrderErr + remErr`,
   proves:
   - `remErr ≤ (L1norm k / T ^ 2) * opNorm`, and
   - `totalErr ≤ (C_A / (lam * T) + L1norm k / T ^ 2) * opNorm`.

3. **Part 3 (`ThmIUSecondOrder` & `DBDrivenRelaxationBridge`) — Theorem `thm:iu-second-order`
   (Global `O(1/T^2)` under IU) + Explicit Detailed-Balance Bridge (`eq:dbDrivenRelaxation`):**
   - Given `0 < B_N ≤ C_N`, `lam > 0`, `T > 0`, `s ∈ [0, 1]`, nonnegative global error
     quantities `remGlobal, firstOrderGlobal, totalGlobal ≥ 0`, and nonnegative integrable `k`
     on `[0, ∞)` with
     - `remGlobal ≤ (1 / T) * (∫ r in (0 : ℝ)..s, k (T * (s - r)))`,
     - `firstOrderGlobal ≤ (B_N / (lam * T)) * (1 + Real.log (C_N / B_N))`,
     - `totalGlobal ≤ firstOrderGlobal + remGlobal`,
     proves:
     - `remGlobal ≤ L1norm k / T ^ 2`, and
     - `totalGlobal ≤ (B_N / (lam * T)) * (1 + Real.log (C_N / B_N)) + L1norm k / T ^ 2`.
   - Scenario 1 bridge check (`eq:dbDrivenRelaxation`): for any `D_star ≥ 0` and `lam_star > 0`,
     the exponential driven-relaxation envelope
     `dbEnvelope D_star lam_star t := D_star * Real.exp (-lam_star * t / 2)`
     is nonnegative on `[0, ∞)`, `MeasureTheory.IntegrableOn` `Set.Ici (0 : ℝ)`, has exact
     integral `∫ t in Set.Ici (0 : ℝ), D_star * Real.exp (-lam_star * t / 2) = 2 * D_star / lam_star`,
     and recovers the exact `2 * D_star / (T ^ 2 * lam_star)` remainder bound of
     Theorem `thm:db-adiabatic`.
-/

namespace QIMP.IUSecondOrder

open MeasureTheory intervalIntegral

/-- Exact Lebesgue integral `∫ t in Set.Ici (0 : ℝ), k t` of a nonnegative envelope `k : ℝ → ℝ`
over `[0, ∞)`. Under the hypotheses `MeasureTheory.IntegrableOn k (Set.Ici (0 : ℝ))` and
`∀ t : ℝ, 0 ≤ t → 0 ≤ k t`, this equals the `L^1([0, ∞))` norm `‖k‖_{L^1([0, ∞))}`. -/
noncomputable def L1norm (k : ℝ → ℝ) : ℝ :=
  ∫ t in Set.Ici (0 : ℝ), k t

/-- Scenario 1 detailed-balance driven-relaxation envelope (`eq:dbDrivenRelaxation`):
`k_N(t) = D_* * exp (-λ_* * t / 2)`. -/
noncomputable def dbEnvelope (D_star lam_star t : ℝ) : ℝ :=
  D_star * Real.exp (-lam_star * t / 2)

/-- Part 1 — Core `O(1/T^2)` change-of-variables remainder lemma:
for every `T > 0`, `s ∈ [0, 1]`, and nonnegative integrable envelope `k` on `[0, ∞)`,
`(1 / T) * ∫ r in 0..s, k (T * (s - r)) ≤ (∫ t in [0, ∞), k t) / T ^ 2`. -/
def CoreRemainderLemma : Prop :=
  ∀ (T s : ℝ) (k : ℝ → ℝ),
    0 < T →
    s ∈ Set.Icc (0 : ℝ) 1 →
    MeasureTheory.IntegrableOn k (Set.Ici (0 : ℝ)) →
    (∀ t : ℝ, 0 ≤ t → 0 ≤ k t) →
    (1 / T) * (∫ r in (0 : ℝ)..s, k (T * (s - r))) ≤ (∫ t in Set.Ici (0 : ℝ), k t) / T ^ 2

/-- Part 2 — Proposition `prop:liu-second-order`: Local `O(1/T^2)` adiabatic expansion under
Local Infinitesimal Uniformity (LIU) and an `L^1([0, ∞))` driven-relaxation envelope `k`. -/
def PropLIUSecondOrder : Prop :=
  ∀ (C_A lam T s opNorm remErr firstOrderErr totalErr : ℝ) (k : ℝ → ℝ),
    0 < C_A →
    0 < lam →
    0 < T →
    s ∈ Set.Icc (0 : ℝ) 1 →
    0 ≤ opNorm →
    0 ≤ remErr →
    0 ≤ firstOrderErr →
    0 ≤ totalErr →
    MeasureTheory.IntegrableOn k (Set.Ici (0 : ℝ)) →
    (∀ t : ℝ, 0 ≤ t → 0 ≤ k t) →
    remErr ≤ (opNorm / T) * (∫ r in (0 : ℝ)..s, k (T * (s - r))) →
    firstOrderErr ≤ (C_A / (lam * T)) * opNorm →
    totalErr ≤ firstOrderErr + remErr →
    remErr ≤ (L1norm k / T ^ 2) * opNorm ∧
    totalErr ≤ (C_A / (lam * T) + L1norm k / T ^ 2) * opNorm

/-- Part 3a — Theorem `thm:iu-second-order`: Global `O(1/T^2)` adiabatic expansion under
Global Infinitesimal Uniformity (IU) and an `L^1([0, ∞))` driven-relaxation envelope `k`. -/
def ThmIUSecondOrder : Prop :=
  ∀ (B_N C_N lam T s remGlobal firstOrderGlobal totalGlobal : ℝ) (k : ℝ → ℝ),
    0 < B_N →
    B_N ≤ C_N →
    0 < lam →
    0 < T →
    s ∈ Set.Icc (0 : ℝ) 1 →
    0 ≤ remGlobal →
    0 ≤ firstOrderGlobal →
    0 ≤ totalGlobal →
    MeasureTheory.IntegrableOn k (Set.Ici (0 : ℝ)) →
    (∀ t : ℝ, 0 ≤ t → 0 ≤ k t) →
    remGlobal ≤ (1 / T) * (∫ r in (0 : ℝ)..s, k (T * (s - r))) →
    firstOrderGlobal ≤ (B_N / (lam * T)) * (1 + Real.log (C_N / B_N)) →
    totalGlobal ≤ firstOrderGlobal + remGlobal →
    remGlobal ≤ L1norm k / T ^ 2 ∧
    totalGlobal ≤ (B_N / (lam * T)) * (1 + Real.log (C_N / B_N)) + L1norm k / T ^ 2

/-- Part 3b — Scenario 1 detailed-balance bridge check (`eq:dbDrivenRelaxation`):
for `D_* ≥ 0` and `λ_* > 0`, the exponential envelope `k_N(t) = D_* * exp (-λ_* * t / 2)`
is nonnegative and integrable on `[0, ∞)` with exact `L^1([0, ∞))` integral `2 * D_* / λ_*`,
recovering the exact `2 * D_* / (T ^ 2 * λ_*)` remainder bound of Theorem `thm:db-adiabatic`. -/
def DBDrivenRelaxationBridge : Prop :=
  ∀ (D_star lam_star : ℝ),
    0 ≤ D_star →
    0 < lam_star →
    (∀ t : ℝ, 0 ≤ t → 0 ≤ dbEnvelope D_star lam_star t) ∧
    MeasureTheory.IntegrableOn (dbEnvelope D_star lam_star) (Set.Ici (0 : ℝ)) ∧
    (∫ t in Set.Ici (0 : ℝ), D_star * Real.exp (-lam_star * t / 2)) = 2 * D_star / lam_star ∧
    (∀ (T s : ℝ), 0 < T → s ∈ Set.Icc (0 : ℝ) 1 →
      (1 / T) * (∫ r in (0 : ℝ)..s, dbEnvelope D_star lam_star (T * (s - r))) ≤
        2 * D_star / (T ^ 2 * lam_star))

/-- Combined locked target proposition for Proposition `prop:liu-second-order`,
Theorem `thm:iu-second-order`, and the Scenario 1 detailed-balance bridge. -/
def TargetProp : Prop :=
  CoreRemainderLemma ∧
  PropLIUSecondOrder ∧
  ThmIUSecondOrder ∧
  DBDrivenRelaxationBridge

/-- Mandatory non-vacuity witness obligation: exhibits a genuinely non-trivial instance
with `k(t) = D_* * exp (-λ_* * t / 2)` at `D_* = 1`, `λ_* = 2`, `B_N = 1`, `C_N = Real.exp 1`,
`T = 2`, `s = 1`, `opNorm = 1`, proving `L1norm k = 1 > 0` and showing that all hypotheses of
`CoreRemainderLemma`, `PropLIUSecondOrder`, `ThmIUSecondOrder`, and `DBDrivenRelaxationBridge`
are simultaneously satisfied by strictly positive error quantities. -/
def WitnessProp : Prop :=
  ∃ (D_star lam_star C_A B_N C_N lam T s opNorm
      remErr firstOrderErr totalErr
      remGlobal firstOrderGlobal totalGlobal : ℝ)
    (k : ℝ → ℝ),
    D_star = 1 ∧
    lam_star = 2 ∧
    B_N = 1 ∧
    C_N = Real.exp 1 ∧
    T = 2 ∧
    s = 1 ∧
    opNorm = 1 ∧
    k = dbEnvelope D_star lam_star ∧
    0 ≤ D_star ∧
    0 < lam_star ∧
    0 < C_A ∧
    0 < B_N ∧
    B_N < C_N ∧
    0 < lam ∧
    0 < T ∧
    s ∈ Set.Icc (0 : ℝ) 1 ∧
    0 ≤ opNorm ∧
    MeasureTheory.IntegrableOn k (Set.Ici (0 : ℝ)) ∧
    (∀ t : ℝ, 0 ≤ t → 0 ≤ k t) ∧
    L1norm k = 1 ∧
    0 < L1norm k ∧
    -- Strictly positive LIU error witness (Part 2):
    0 < remErr ∧
    0 < firstOrderErr ∧
    0 < totalErr ∧
    remErr ≤ (opNorm / T) * (∫ r in (0 : ℝ)..s, k (T * (s - r))) ∧
    firstOrderErr ≤ (C_A / (lam * T)) * opNorm ∧
    totalErr ≤ firstOrderErr + remErr ∧
    -- Strictly positive Global IU error witness (Part 3):
    0 < remGlobal ∧
    0 < firstOrderGlobal ∧
    0 < totalGlobal ∧
    remGlobal ≤ (1 / T) * (∫ r in (0 : ℝ)..s, k (T * (s - r))) ∧
    firstOrderGlobal ≤ (B_N / (lam * T)) * (1 + Real.log (C_N / B_N)) ∧
    totalGlobal ≤ firstOrderGlobal + remGlobal

end QIMP.IUSecondOrder
