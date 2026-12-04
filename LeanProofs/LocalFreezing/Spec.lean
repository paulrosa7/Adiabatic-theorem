import Mathlib.MeasureTheory.Integral.IntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Locked Specification: Lemma `lem:local-freezing`
(Local Freezing and Static Comparison of Driven Lindblad Dynamics)

Formalizes all four core mathematical steps of Lemma `lem:local-freezing` from
Rosa-Ruiz, Scandi, Alhambra (*Adiabatic theorem for open systems*, Section 4,
Subsection *Volume-independent local adiabatic theorem for extensive drives*):

1. **Part 1 (`ShellSeriesProperties`) — Shell-series summability & positivity:**
   For every lattice dimension `d : ℕ`, geometric prefactor `κ > 0`, Lieb–Robinson
   constant `C_LR ≥ 0`, and spatial decay rate `μ > 0`, the shifted shell series
   `shellTerm d μ k := ((1 + (k + 1 : ℝ)) ^ d) * Real.exp (-μ * (k : ℝ))`
   (where `k : ℕ` corresponds to shell index `k' = k + 1 ≥ 1`) is `Summable`, has
   nonnegative sum `0 ≤ ∑' k : ℕ, shellTerm d μ k`, and yields a strictly positive
   volume-independent freezing constant `0 < C_fr d κ C_LR μ`.

2. **Part 2 (`GeometricShellDecomposition`) — Volume-growth & shell-decomposition
   inequality (Eq. `eq:freezing-integrand`):**
   - Core ball growth: `(2 + v * t_r) ^ d ≤ (2 : ℝ) ^ d * (1 + v * t_r) ^ d`;
   - Tail shell growth: `(2 + v * t_r + (k + 1 : ℝ)) ^ d ≤ (2 : ℝ) ^ d * (1 + v * t_r) ^ d * (1 + (k + 1 : ℝ)) ^ d`
     for every `k : ℕ`;
   - Core + tail assembly using `(cardA : ℝ) ≤ (cardA : ℝ) ^ 2` (for `1 ≤ cardA`) and
     `2 * C_fr d κ C_LR μ = κ * (2 : ℝ) ^ d * (1 + C_LR * ∑' k : ℕ, shellTerm d μ k)`.

3. **Part 3 (`DrivenToFrozenBound`) — Part (a) Driven-to-frozen time integral
   (Eq. `eq:local-freezing`):**
   For `T > 0`, `0 ≤ u ≤ s ≤ 1`, and `τ := T * (s - u)`:
   `2 * T * (∫ r in u..s, (r - u) * (1 + v * (T * (s - r))) ^ d) ≤ τ ^ 2 * (1 + v * τ) ^ d / T`,
   yielding `err_a ≤ C_fr d κ C_LR μ * (cardA : ℝ) ^ 2 * Jdot * opNorm * (τ ^ 2 * (1 + v * τ) ^ d / T)`.

4. **Part 4 (`FrozenToFrozenBound`) — Part (b) Frozen-to-frozen time integral
   (Eq. `eq:local-freezing-static`):**
   For `u, s ∈ Set.Icc (0 : ℝ) 1` and `τ ≥ 0`:
   `(∫ t in (0 : ℝ)..τ, (1 + v * (τ - t)) ^ d) ≤ τ * (1 + v * τ) ^ d`,
   yielding `err_b ≤ 2 * C_fr d κ C_LR μ * (cardA : ℝ) ^ 2 * Jdot * opNorm * |s - u| * τ * (1 + v * τ) ^ d`.
-/

namespace QIMP.LocalFreezing

open MeasureTheory intervalIntegral

/-- Shifted Lieb–Robinson tail shell term corresponding to paper shell index `k' = k + 1 ≥ 1`:
`((1 + k') ^ d) * Real.exp (-μ * (k' - 1)) = ((1 + (k + 1 : ℝ)) ^ d) * Real.exp (-μ * (k : ℝ))`.
Indexing `k : ℕ` from `0` avoids truncated `ℕ` subtraction `k' - 1`. -/
noncomputable def shellTerm (d : ℕ) (μ : ℝ) (k : ℕ) : ℝ :=
  ((1 + (k + 1 : ℝ)) ^ d) * Real.exp (-μ * (k : ℝ))

/-- Volume-independent local freezing constant `C_fr` from Lemma `lem:local-freezing`:
`κ * (2 : ℝ) ^ d / 2 * (1 + C_LR * (∑' k : ℕ, shellTerm d μ k))`.
Writing `(2 : ℝ) ^ d / 2` instead of `2 ^ (d - 1)` avoids truncated `ℕ` subtraction at `d = 0`
so that `2 * C_fr d κ C_LR μ = κ * (2 : ℝ) ^ d * (1 + C_LR * ∑' k : ℕ, shellTerm d μ k)`
holds uniformly for every `d : ℕ`. -/
noncomputable def C_fr (d : ℕ) (κ C_LR μ : ℝ) : ℝ :=
  κ * (2 : ℝ) ^ d / 2 * (1 + C_LR * (∑' k : ℕ, shellTerm d μ k))

/-- Part 1 — Shell-series summability, nonnegativity, and strict positivity of `C_fr`. -/
def ShellSeriesProperties : Prop :=
  ∀ (d : ℕ) (κ C_LR μ : ℝ),
    0 < κ →
    0 ≤ C_LR →
    0 < μ →
    Summable (shellTerm d μ) ∧
    0 ≤ (∑' k : ℕ, shellTerm d μ k) ∧
    0 < C_fr d κ C_LR μ

/-- Part 2 — Geometric volume-growth inequalities and core-plus-tail shell decomposition
(Eq. `eq:freezing-integrand`). -/
def GeometricShellDecomposition : Prop :=
  ∀ (d cardA : ℕ) (κ C_LR μ v Jdot opNorm t_r delta : ℝ),
    0 < κ →
    0 ≤ C_LR →
    0 < μ →
    0 ≤ v →
    0 ≤ Jdot →
    1 ≤ cardA →
    0 ≤ opNorm →
    0 ≤ t_r →
    0 ≤ delta →
    (2 + v * t_r) ^ d ≤ (2 : ℝ) ^ d * (1 + v * t_r) ^ d ∧
    (∀ k : ℕ,
      (2 + v * t_r + (k + 1 : ℝ)) ^ d ≤
        (2 : ℝ) ^ d * (1 + v * t_r) ^ d * (1 + (k + 1 : ℝ)) ^ d) ∧
    κ * (2 : ℝ) ^ d * (cardA : ℝ) * Jdot * delta * (1 + v * t_r) ^ d * opNorm +
      κ * (2 : ℝ) ^ d * C_LR * (∑' k : ℕ, shellTerm d μ k) *
        (cardA : ℝ) ^ 2 * Jdot * delta * (1 + v * t_r) ^ d * opNorm ≤
      2 * C_fr d κ C_LR μ * (cardA : ℝ) ^ 2 * Jdot * delta * (1 + v * t_r) ^ d * opNorm

/-- Part 3 — Lemma `lem:local-freezing`(a): Driven-to-frozen time-integral estimate and
integrated Heisenberg comparison bound (Eq. `eq:local-freezing`). -/
def DrivenToFrozenBound : Prop :=
  ∀ (d cardA : ℕ) (κ C_LR μ v Jdot opNorm T u s err_a : ℝ),
    0 < κ →
    0 ≤ C_LR →
    0 < μ →
    0 ≤ v →
    0 ≤ Jdot →
    1 ≤ cardA →
    0 ≤ opNorm →
    0 < T →
    0 ≤ u →
    u ≤ s →
    s ≤ 1 →
    let τ : ℝ := T * (s - u);
    2 * T * (∫ r in u..s, (r - u) * (1 + v * (T * (s - r))) ^ d) ≤
      τ ^ 2 * (1 + v * τ) ^ d / T ∧
    (err_a ≤
      T * (∫ r in u..s,
        2 * C_fr d κ C_LR μ * (cardA : ℝ) ^ 2 * Jdot * (r - u) *
          (1 + v * (T * (s - r))) ^ d * opNorm) →
      err_a ≤
        C_fr d κ C_LR μ * (cardA : ℝ) ^ 2 * Jdot * opNorm *
          (τ ^ 2 * (1 + v * τ) ^ d / T))

/-- Part 4 — Lemma `lem:local-freezing`(b): Frozen-to-frozen static time-integral estimate
and integrated Heisenberg comparison bound (Eq. `eq:local-freezing-static`). -/
def FrozenToFrozenBound : Prop :=
  ∀ (d cardA : ℕ) (κ C_LR μ v Jdot opNorm u s τ err_b : ℝ),
    0 < κ →
    0 ≤ C_LR →
    0 < μ →
    0 ≤ v →
    0 ≤ Jdot →
    1 ≤ cardA →
    0 ≤ opNorm →
    u ∈ Set.Icc (0 : ℝ) 1 →
    s ∈ Set.Icc (0 : ℝ) 1 →
    0 ≤ τ →
    (∫ t in (0 : ℝ)..τ, (1 + v * (τ - t)) ^ d) ≤ τ * (1 + v * τ) ^ d ∧
    (err_b ≤
      (∫ t in (0 : ℝ)..τ,
        2 * C_fr d κ C_LR μ * (cardA : ℝ) ^ 2 * Jdot * |s - u| *
          (1 + v * (τ - t)) ^ d * opNorm) →
      err_b ≤
        2 * C_fr d κ C_LR μ * (cardA : ℝ) ^ 2 * Jdot * opNorm *
          |s - u| * τ * (1 + v * τ) ^ d)

/-- Combined locked target proposition for Lemma `lem:local-freezing`. -/
def TargetProp : Prop :=
  ShellSeriesProperties ∧
  GeometricShellDecomposition ∧
  DrivenToFrozenBound ∧
  FrozenToFrozenBound

/-- Mandatory non-vacuity witness obligation: exhibits a genuinely non-trivial 2D lattice
instance (`d = 2`, `κ = 1`, `C_LR = 1`, `μ = 1`, `v = 1`, `Jdot = 1`, `cardA = 2`,
`opNorm = 1`, `T = 4`, `u = 0`, `s = 1 / 2`, so `τ = T * (s - u) = 2 > 0` and
`cardA ^ 2 = 4 > 2`), proving that every hypothesis of Parts 1–4 is simultaneously inhabited
with strictly positive `C_fr`, `t_r`, `delta`, `err_a`, and `err_b`. -/
def WitnessProp : Prop :=
  ∃ (d cardA : ℕ) (κ C_LR μ v Jdot opNorm T u s τ t_r delta err_a err_b : ℝ),
    d = 2 ∧
    κ = 1 ∧
    C_LR = 1 ∧
    μ = 1 ∧
    v = 1 ∧
    Jdot = 1 ∧
    cardA = 2 ∧
    opNorm = 1 ∧
    T = 4 ∧
    u = 0 ∧
    s = 1 / 2 ∧
    τ = T * (s - u) ∧
    τ = 2 ∧
    0 < τ ∧
    0 < κ ∧
    0 ≤ C_LR ∧
    0 < μ ∧
    0 ≤ v ∧
    0 ≤ Jdot ∧
    1 ≤ cardA ∧
    (cardA : ℝ) < (cardA : ℝ) ^ 2 ∧
    0 ≤ opNorm ∧
    0 < T ∧
    0 ≤ u ∧
    u ≤ s ∧
    s ≤ 1 ∧
    u ∈ Set.Icc (0 : ℝ) 1 ∧
    s ∈ Set.Icc (0 : ℝ) 1 ∧
    0 < t_r ∧
    0 < delta ∧
    Summable (shellTerm d μ) ∧
    0 < C_fr d κ C_LR μ ∧
    0 < err_a ∧
    err_a ≤
      T * (∫ r in u..s,
        2 * C_fr d κ C_LR μ * (cardA : ℝ) ^ 2 * Jdot * (r - u) *
          (1 + v * (T * (s - r))) ^ d * opNorm) ∧
    0 < err_b ∧
    err_b ≤
      (∫ t in (0 : ℝ)..τ,
        2 * C_fr d κ C_LR μ * (cardA : ℝ) ^ 2 * Jdot * |s - u| *
          (1 + v * (τ - t)) ^ d * opNorm)

end QIMP.LocalFreezing
