import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Filter.AtTopBot
import Mathlib.Order.Monotone.Basic

/-!
# Locked Specification: Theorem `thm:ulm-local-adiabatic` & Corollary `cor:mixing-rates`
(Volume-Independent Local Adiabatic Theorem for Extensive Drives & All Four Explicit Mixing Regimes)

Formalizes both parts of the volume-independent local adiabatic theorem and its four explicit
mixing-rate corollaries from Rosa-Ruiz, Scandi, Alhambra (*Adiabatic theorem for open systems*,
Section 4, Subsection *Volume-independent local adiabatic theorem for extensive drives*):

1. **Part A — Theorem `thm:ulm-local-adiabatic` (Both Case 1 `τ ≤ T * s` and Case 2 `T * s < τ`):**
   With lattice dimension `d : ℕ`, local freezing prefactor `K_fr ≥ 0` (representing
   `C_fr * |A|^2 * Jdot`), Lieb–Robinson velocity `v ≥ 0`, and nonnegative antitone mixing envelope
   `phi : ℝ → ℝ` (`IsULMDecay phi`), define:
   - `freezeTerm d K_fr v T τ := K_fr * (τ ^ 2 * (1 + v * τ) ^ d / T)`
   - `errBound d K_fr v phi T τ := 3 * freezeTerm d K_fr v T τ + 2 * phi τ`

   - **`PartA_Case1` (Long-time regime `τ ≤ T * s`):** setting `u := s - τ / T`, proves
     `u ∈ Set.Icc (0 : ℝ) s` and `|Δ| ≤ errBound d K_fr v phi T τ` from the 3-term decomposition
     combining Lemma `lem:local-freezing`(a), `𝒦`-ULM on `σ_T(u)`, and Lemma `lem:local-freezing`(b)
     + `𝒦`-ULM on `ρ_u`.
   - **`PartA_Case2` (Short-time regime `T * s < τ`):** setting `τ' := T * s`, proves
     `0 ≤ τ' ∧ τ' < τ` and `|Δ| ≤ errBound d K_fr v phi T τ` from the 2-term decomposition
     combining Lemma `lem:local-freezing`(a) at `τ'` and Lemma `lem:local-freezing`(b) at `u = 0`
     + `𝒦`-ULM on `ρ_0`.
   - **`PartA_Unified`:** combines both cases cleanly via `by_cases h : τ ≤ T * s` to obtain the
     unified pointwise bound `∀ s ∈ Set.Icc (0 : ℝ) 1, |Δ s| ≤ errBound d K_fr v phi T τ` for all
     `T > 0` and `τ > 0`.

2. **Part B — Corollary `cor:mixing-rates` (All 4 explicit mixing regimes with exact constants
   and asymptotic convergence to `0`):**
   - **(a) `PartB_ExpMixing`:** `phi t = C_A * exp (-λ * t)` (`C_A > 0`, `λ > 0`), `T ≥ exp 1`,
     `τ = log T / λ` ⇒ `errBound ≤ (3 * K_fr * (1 + v / λ)^d / λ^2 + 2 * C_A) * ((log T)^(d + 2) / T)`
     and `Tendsto ... atTop (nhds 0)`.
   - **(b) `PartB_StretchedExpMixing`:** `phi t = C_A * exp (-c * t^β)` (`C_A > 0`, `c > 0`,
     `0 < β < 1`), `T ≥ exp (max c 1)`, `τ = (log T / c)^(1 / β)` ⇒
     `errBound ≤ (3 * K_fr * (1 + v)^d / c^((d + 2) / β) + 2 * C_A) * ((log T)^((d + 2) / β) / T)`
     and `Tendsto ... atTop (nhds 0)`.
   - **(c) `PartB_PolyMixing`:** `phi t = C_A * (1 + t)^(-α)` (`C_A > 0`, `α > 0`), `T ≥ 1`,
     `τ = T^(1 / (α + d + 2))` ⇒
     `errBound ≤ (3 * K_fr * (1 + v)^d + 2 * C_A) * T^(-(α / (α + d + 2)))`
     and `Tendsto ... atTop (nhds 0)`.
   - **(d) `PartB_ArbitraryMixing`:** arbitrary `phi` with `IsULMDecay phi` and
     `Filter.Tendsto phi Filter.atTop (nhds 0)`, setting `τ(T) = T^(1 / (2 * (d + 2)))` ⇒
     `Filter.Tendsto (fun T => errBound d K_fr v phi T (τ T)) Filter.atTop (nhds 0)`.
-/

namespace QIMP.ULMLocalAdiabatic

/-- Validity predicate for a uniform local mixing (ULM) decay envelope `φ_A : ℝ → ℝ`:
antitone (nonincreasing) and nonnegative on `[0, ∞)`. -/
def IsULMDecay (phi : ℝ → ℝ) : Prop :=
  AntitoneOn phi (Set.Ici (0 : ℝ)) ∧ ∀ t : ℝ, 0 ≤ t → 0 ≤ phi t

/-- Local freezing error term `K_fr * (τ ^ 2 * (1 + v * τ) ^ d / T)` from
Lemma `lem:local-freezing`, where `K_fr ≥ 0` represents `C_fr * |A|^2 * Jdot`. -/
noncomputable def freezeTerm (d : ℕ) (K_fr v T τ : ℝ) : ℝ :=
  K_fr * (τ ^ 2 * (1 + v * τ) ^ d / T)

/-- Total volume-independent local adiabatic error bound from Theorem `thm:ulm-local-adiabatic`:
`3 * freezeTerm d K_fr v T τ + 2 * phi τ`. -/
noncomputable def errBound (d : ℕ) (K_fr v : ℝ) (phi : ℝ → ℝ) (T τ : ℝ) : ℝ :=
  3 * freezeTerm d K_fr v T τ + 2 * phi τ

/-- Exponential / rapid mixing envelope `φ_A(t) = C_A * exp (-λ * t)`. -/
noncomputable def expMix (C_A lam t : ℝ) : ℝ :=
  C_A * Real.exp (-lam * t)

/-- Stretched-exponential mixing envelope `φ_A(t) = C_A * exp (-c * t ^ β)`. -/
noncomputable def stretchedExpMix (C_A c β t : ℝ) : ℝ :=
  C_A * Real.exp (-c * t ^ β)

/-- Polynomial / diffusive mixing envelope `φ_A(t) = C_A * (1 + t) ^ (-α)`. -/
noncomputable def polyMix (C_A α t : ℝ) : ℝ :=
  C_A * (1 + t) ^ (-α)

/-- Two-case local freezing + `𝒦`-ULM decomposition hypothesis at rescaled time `s ∈ [0, 1]`
for an observable expectation difference `Δ` (representing `Tr(O_A(σ_T(s) - ρ_s))` with
`‖O_A‖_∞ ≤ 1`):
- In Case 1 (`τ ≤ T * s`), setting `u := s - τ / T`, there exist `t₁, t₂, t₃` satisfying the
  Lemma `lem:local-freezing`(a), `𝒦`-ULM on `σ_T(u)`, and Lemma `lem:local-freezing`(b) + `𝒦`-ULM
  on `ρ_u` bounds.
- In Case 2 (`T * s < τ`), setting `τ' := T * s`, there exist `t₁', t₂'` satisfying the
  Lemma `lem:local-freezing`(a) at `τ'` and Lemma `lem:local-freezing`(b) at `u = 0` + `𝒦`-ULM
  on `ρ_0` bounds. -/
def HasULMDecomposition (d : ℕ) (K_fr v T τ s Δ : ℝ) (phi : ℝ → ℝ) : Prop :=
  (τ ≤ T * s →
    let u : ℝ := s - τ / T;
    ∃ t₁ t₂ t₃ : ℝ,
      |Δ| ≤ |t₁| + |t₂| + |t₃| ∧
      |t₁| ≤ freezeTerm d K_fr v T τ ∧
      |t₂| ≤ phi τ ∧
      |t₃| ≤ 2 * K_fr * |s - u| * τ * (1 + v * τ) ^ d + phi τ) ∧
  (T * s < τ →
    let τ' : ℝ := T * s;
    ∃ t₁' t₂' : ℝ,
      |Δ| ≤ |t₁'| + |t₂'| ∧
      |t₁'| ≤ freezeTerm d K_fr v T τ' ∧
      |t₂'| ≤ 2 * K_fr * |s - 0| * τ * (1 + v * τ) ^ d + phi τ)

/-- Part A (Case 1) — Theorem `thm:ulm-local-adiabatic`, long-time regime `τ ≤ T * s`:
sets `u := s - τ / T`, proves `u ∈ Set.Icc (0 : ℝ) s`, and establishes
`|Δ| ≤ 3 * freezeTerm d K_fr v T τ + 2 * phi τ`. -/
def PartA_Case1 : Prop :=
  ∀ (d : ℕ) (K_fr v T τ s Δ t₁ t₂ t₃ : ℝ) (phi : ℝ → ℝ),
    0 ≤ K_fr →
    0 ≤ v →
    0 < T →
    0 < τ →
    s ∈ Set.Icc (0 : ℝ) 1 →
    IsULMDecay phi →
    τ ≤ T * s →
    let u : ℝ := s - τ / T;
    |Δ| ≤ |t₁| + |t₂| + |t₃| →
    |t₁| ≤ freezeTerm d K_fr v T τ →
    |t₂| ≤ phi τ →
    |t₃| ≤ 2 * K_fr * |s - u| * τ * (1 + v * τ) ^ d + phi τ →
    u ∈ Set.Icc (0 : ℝ) s ∧
    |Δ| ≤ errBound d K_fr v phi T τ

/-- Part A (Case 2) — Theorem `thm:ulm-local-adiabatic`, short-time regime `T * s < τ`:
sets `τ' := T * s`, proves `0 ≤ τ' ∧ τ' < τ`, and establishes
`|Δ| ≤ 3 * freezeTerm d K_fr v T τ + 2 * phi τ`. -/
def PartA_Case2 : Prop :=
  ∀ (d : ℕ) (K_fr v T τ s Δ t₁' t₂' : ℝ) (phi : ℝ → ℝ),
    0 ≤ K_fr →
    0 ≤ v →
    0 < T →
    0 < τ →
    s ∈ Set.Icc (0 : ℝ) 1 →
    IsULMDecay phi →
    T * s < τ →
    let τ' : ℝ := T * s;
    |Δ| ≤ |t₁'| + |t₂'| →
    |t₁'| ≤ freezeTerm d K_fr v T τ' →
    |t₂'| ≤ 2 * K_fr * |s - 0| * τ * (1 + v * τ) ^ d + phi τ →
    (0 ≤ τ' ∧ τ' < τ) ∧
    |Δ| ≤ errBound d K_fr v phi T τ

/-- Part A (Unified) — Theorem `thm:ulm-local-adiabatic` combining Case 1 (`τ ≤ T * s`) and
Case 2 (`T * s < τ`) for every `s ∈ Set.Icc (0 : ℝ) 1`, `T > 0`, and `τ > 0`. -/
def PartA_Unified : Prop :=
  ∀ (d : ℕ) (K_fr v T τ : ℝ) (phi Δ : ℝ → ℝ),
    0 ≤ K_fr →
    0 ≤ v →
    0 < T →
    0 < τ →
    IsULMDecay phi →
    (∀ s ∈ Set.Icc (0 : ℝ) 1, HasULMDecomposition d K_fr v T τ s (Δ s) phi) →
    ∀ s ∈ Set.Icc (0 : ℝ) 1, |Δ s| ≤ errBound d K_fr v phi T τ

/-- Part B(a) — Corollary `cor:mixing-rates` (a): Exponential / rapid mixing
`φ_A(t) = C_A * exp (-λ * t)` (`C_A > 0`, `λ > 0`).
For `T ≥ Real.exp 1` and `τ := Real.log T / λ`, gives the explicit finite-`T` bound
`errBound ≤ (3 * K_fr * (1 + v / λ) ^ d / λ ^ 2 + 2 * C_A) * ((Real.log T) ^ (d + 2) / T)`
and asymptotic decay to `0` as `T → ∞`. -/
def PartB_ExpMixing : Prop :=
  ∀ (d : ℕ) (K_fr v C_A lam : ℝ),
    0 ≤ K_fr →
    0 ≤ v →
    0 < C_A →
    0 < lam →
    IsULMDecay (expMix C_A lam) ∧
    (∀ T : ℝ, Real.exp 1 ≤ T →
      let τ : ℝ := Real.log T / lam;
      0 < τ ∧
      errBound d K_fr v (expMix C_A lam) T τ ≤
        (3 * K_fr * (1 + v / lam) ^ d / lam ^ 2 + 2 * C_A) *
          ((Real.log T) ^ (d + 2) / T)) ∧
    Filter.Tendsto
      (fun T : ℝ => errBound d K_fr v (expMix C_A lam) T (Real.log T / lam))
      Filter.atTop (nhds (0 : ℝ))

/-- Part B(b) — Corollary `cor:mixing-rates` (b): Stretched-exponential mixing
`φ_A(t) = C_A * exp (-c * t ^ β)` (`C_A > 0`, `c > 0`, `0 < β < 1`).
For `T ≥ Real.exp (max c 1)` and `τ := (Real.log T / c) ^ (1 / β)`, gives the explicit finite-`T`
bound
`errBound ≤ (3 * K_fr * (1 + v) ^ d / c ^ (((d : ℝ) + 2) / β) + 2 * C_A) * ((Real.log T) ^ (((d : ℝ) + 2) / β) / T)`
and asymptotic decay to `0` as `T → ∞`. -/
def PartB_StretchedExpMixing : Prop :=
  ∀ (d : ℕ) (K_fr v C_A c β : ℝ),
    0 ≤ K_fr →
    0 ≤ v →
    0 < C_A →
    0 < c →
    0 < β →
    β < 1 →
    IsULMDecay (stretchedExpMix C_A c β) ∧
    (∀ T : ℝ, Real.exp (max c 1) ≤ T →
      let τ : ℝ := (Real.log T / c) ^ (1 / β);
      0 < τ ∧
      errBound d K_fr v (stretchedExpMix C_A c β) T τ ≤
        (3 * K_fr * (1 + v) ^ d / c ^ (((d : ℝ) + 2) / β) + 2 * C_A) *
          ((Real.log T) ^ (((d : ℝ) + 2) / β) / T)) ∧
    Filter.Tendsto
      (fun T : ℝ =>
        errBound d K_fr v (stretchedExpMix C_A c β) T ((Real.log T / c) ^ (1 / β)))
      Filter.atTop (nhds (0 : ℝ))

/-- Part B(c) — Corollary `cor:mixing-rates` (c): Polynomial / diffusive mixing
`φ_A(t) = C_A * (1 + t) ^ (-α)` (`C_A > 0`, `α > 0`).
For `T ≥ 1` and `τ := T ^ (1 / (α + ((d : ℝ) + 2)))`, gives the explicit finite-`T` bound
`errBound ≤ (3 * K_fr * (1 + v) ^ d + 2 * C_A) * T ^ (-(α / (α + ((d : ℝ) + 2))))`
and asymptotic decay to `0` as `T → ∞`. -/
def PartB_PolyMixing : Prop :=
  ∀ (d : ℕ) (K_fr v C_A α : ℝ),
    0 ≤ K_fr →
    0 ≤ v →
    0 < C_A →
    0 < α →
    IsULMDecay (polyMix C_A α) ∧
    (∀ T : ℝ, 1 ≤ T →
      let τ : ℝ := T ^ (1 / (α + ((d : ℝ) + 2)));
      0 < τ ∧
      errBound d K_fr v (polyMix C_A α) T τ ≤
        (3 * K_fr * (1 + v) ^ d + 2 * C_A) *
          T ^ (-(α / (α + ((d : ℝ) + 2))))) ∧
    Filter.Tendsto
      (fun T : ℝ =>
        errBound d K_fr v (polyMix C_A α) T (T ^ (1 / (α + ((d : ℝ) + 2)))))
      Filter.atTop (nhds (0 : ℝ))

/-- Part B(d) — Corollary `cor:mixing-rates` (d): Arbitrary uniform local mixing
(`IsULMDecay phi` and `Filter.Tendsto phi Filter.atTop (nhds 0)`).
Setting `τ(T) := T ^ (1 / (2 * ((d : ℝ) + 2)))` (strictly positive for `T ≥ 1`), proves
`Filter.Tendsto (fun T => errBound d K_fr v phi T (τ T)) Filter.atTop (nhds 0)`. -/
def PartB_ArbitraryMixing : Prop :=
  ∀ (d : ℕ) (K_fr v : ℝ) (phi : ℝ → ℝ),
    0 ≤ K_fr →
    0 ≤ v →
    IsULMDecay phi →
    Filter.Tendsto phi Filter.atTop (nhds (0 : ℝ)) →
    (∀ T : ℝ, 1 ≤ T → 0 < T ^ (1 / (2 * ((d : ℝ) + 2)))) ∧
    Filter.Tendsto
      (fun T : ℝ => errBound d K_fr v phi T (T ^ (1 / (2 * ((d : ℝ) + 2)))))
      Filter.atTop (nhds (0 : ℝ))

/-- Combined locked target proposition for Theorem `thm:ulm-local-adiabatic` (Part A: Case 1,
Case 2, and Unified) and Corollary `cor:mixing-rates` (Part B: all 4 explicit mixing regimes). -/
def TargetProp : Prop :=
  PartA_Case1 ∧
  PartA_Case2 ∧
  PartA_Unified ∧
  PartB_ExpMixing ∧
  PartB_StretchedExpMixing ∧
  PartB_PolyMixing ∧
  PartB_ArbitraryMixing

/-- Mandatory non-vacuity witness obligation: exhibits a genuinely non-trivial 2D lattice instance
(`d = 2`, `K_fr = 1`, `v = 1`, `C_A = 1`, `lam = 1`, `c = 1`, `β = 1 / 2`, `α = 1`, `T = 4`,
`τ = 1`) simultaneously witnessing:
- **Case 1** (`T = 4`, `s₁ = 1`, `τ = 1`, where `τ ≤ T * s₁` and `u = 3 / 4 ∈ [0, 1]`) with
  strictly positive `Δ₁, t₁, t₂, t₃`,
- **Case 2** (`T = 4`, `s₂ = 1 / 8`, `τ = 1`, where `T * s₂ = 1 / 2 < τ`) with strictly positive
  `Δ₂, t₁', t₂'`,
- a full trajectory `Δ : ℝ → ℝ` on `[0, 1]` satisfying `HasULMDecomposition` at every
  `s ∈ Set.Icc (0 : ℝ) 1` with `0 < Δ s₁` and `0 < Δ s₂`,
- non-degenerate freezing term `freezeTerm d K_fr v T τ = 1 > 0` and finite-`T` thresholds
  `Real.exp 1 ≤ T`, `Real.exp (max c 1) ≤ T`, `1 ≤ T`,
- all **4 distinct mixing functions** (`expMix`, `stretchedExpMix`, `polyMix`, and a 4th distinct
  arbitrary ULM decay envelope `phi_arb`) each satisfying `IsULMDecay`, `Tendsto ... atTop (nhds 0)`,
  and strict positivity at `τ = 1`. -/
def WitnessProp : Prop :=
  ∃ (d : ℕ)
    (K_fr v C_A lam c β α T s₁ s₂ τ Δ₁ t₁ t₂ t₃ Δ₂ t₁' t₂' : ℝ)
    (phi_exp phi_str phi_poly phi_arb Δ : ℝ → ℝ),
    -- Concrete 2D lattice & mixing parameters:
    d = 2 ∧
    K_fr = 1 ∧
    v = 1 ∧
    C_A = 1 ∧
    lam = 1 ∧
    c = 1 ∧
    β = 1 / 2 ∧
    α = 1 ∧
    T = 4 ∧
    s₁ = 1 ∧
    s₂ = 1 / 8 ∧
    τ = 1 ∧
    -- Parameter positivity & regime thresholds:
    0 ≤ K_fr ∧
    0 ≤ v ∧
    0 < C_A ∧
    0 < lam ∧
    0 < c ∧
    0 < β ∧
    β < 1 ∧
    0 < α ∧
    0 < T ∧
    0 < τ ∧
    s₁ ∈ Set.Icc (0 : ℝ) 1 ∧
    s₂ ∈ Set.Icc (0 : ℝ) 1 ∧
    Real.exp 1 ≤ T ∧
    Real.exp (max c 1) ≤ T ∧
    1 ≤ T ∧
    freezeTerm d K_fr v T τ = 1 ∧
    -- All 4 mixing functions (valid ULM decay envelopes vanishing at ∞):
    phi_exp = expMix C_A lam ∧
    phi_str = stretchedExpMix C_A c β ∧
    phi_poly = polyMix C_A α ∧
    IsULMDecay phi_exp ∧
    Filter.Tendsto phi_exp Filter.atTop (nhds (0 : ℝ)) ∧
    0 < phi_exp τ ∧
    IsULMDecay phi_str ∧
    Filter.Tendsto phi_str Filter.atTop (nhds (0 : ℝ)) ∧
    0 < phi_str τ ∧
    IsULMDecay phi_poly ∧
    Filter.Tendsto phi_poly Filter.atTop (nhds (0 : ℝ)) ∧
    0 < phi_poly τ ∧
    IsULMDecay phi_arb ∧
    Filter.Tendsto phi_arb Filter.atTop (nhds (0 : ℝ)) ∧
    0 < phi_arb τ ∧
    phi_arb ≠ phi_exp ∧
    phi_arb ≠ phi_str ∧
    phi_arb ≠ phi_poly ∧
    -- Case 1 non-trivial witness (T = 4, s₁ = 1, τ = 1 ⇒ τ ≤ T * s₁):
    τ ≤ T * s₁ ∧
    (let u : ℝ := s₁ - τ / T;
      u ∈ Set.Icc (0 : ℝ) s₁ ∧
      0 < Δ₁ ∧
      0 < t₁ ∧
      0 < t₂ ∧
      0 < t₃ ∧
      |Δ₁| ≤ |t₁| + |t₂| + |t₃| ∧
      |t₁| ≤ freezeTerm d K_fr v T τ ∧
      |t₂| ≤ phi_exp τ ∧
      |t₃| ≤ 2 * K_fr * |s₁ - u| * τ * (1 + v * τ) ^ d + phi_exp τ) ∧
    -- Case 2 non-trivial witness (T = 4, s₂ = 1/8, τ = 1 ⇒ T * s₂ < τ):
    T * s₂ < τ ∧
    (let τ' : ℝ := T * s₂;
      0 < τ' ∧
      τ' < τ ∧
      0 < Δ₂ ∧
      0 < t₁' ∧
      0 < t₂' ∧
      |Δ₂| ≤ |t₁'| + |t₂'| ∧
      |t₁'| ≤ freezeTerm d K_fr v T τ' ∧
      |t₂'| ≤ 2 * K_fr * |s₂ - 0| * τ * (1 + v * τ) ^ d + phi_exp τ) ∧
    -- Unified trajectory witness over all s ∈ [0, 1]:
    (∀ s ∈ Set.Icc (0 : ℝ) 1, HasULMDecomposition d K_fr v T τ s (Δ s) phi_exp) ∧
    0 < Δ s₁ ∧
    0 < Δ s₂

end QIMP.ULMLocalAdiabatic
