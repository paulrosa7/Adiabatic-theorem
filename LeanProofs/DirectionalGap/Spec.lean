import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ConjTranspose
import Mathlib.Data.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral
import Mathlib.Data.Real.Sqrt

/-!
# Locked Specification: Section `sec:directional-gap` (Directional Gap `Δ_V` on Minimal Common Invariant Subspace `V`)

Formalizes the algebraic-spectral and analytical pillars of Section `sec:directional-gap` from
Rosa-Ruiz, Scandi, Alhambra (*Adiabatic theorem for open systems*, Section 3):

1. **Part A — Minimal Common Invariant Subspace `V`, Drazin Invariance `L_s^# V = V`, and Gap Monotonicity**
   on genuine finite-dimensional complex matrix spaces `Matrix (Fin d) (Fin d) ℂ`:
   - **Part A (i) (`PartA1MinimalInvariant`):**
     Defines `tracelessSubmodule d := LinearMap.ker (Matrix.traceLinearMap (Fin d) ℂ ℂ)` and
     `minimalInvariantSubspace L drho` as the exact submodule lattice infimum
     `sInf {W | W ≤ tracelessSubmodule d ∧ (∀ s ∈ [0, 1], drho s ∈ W) ∧ (∀ s ∈ [0, 1], L s W ⊆ W)}`.
     Establishes `V ≤ tracelessSubmodule d`, `∀ s ∈ [0, 1], drho s ∈ V`,
     `∀ s ∈ [0, 1], ∀ X ∈ V, L s X ∈ V`, and universal minimality `V ≤ W` for every common
     `L`-invariant subspace `W` containing `drho` (e.g., `V_n ⊆ W_n` in the mean-field Heisenberg model).
   - **Part A (ii) (`PartA2DrazinInvariance`):**
     Uses finite-dimensionality of `Matrix (Fin d) (Fin d) ℂ` to prove that for any `s ∈ [0, 1]`,
     if `L s` is injective on `tracelessSubmodule d` and `Lsharp` is its Drazin inverse on
     `tracelessSubmodule d`, then `L s` is bijective on `V` (`L_s V = V`), `Lsharp` maps `V`
     bijectively onto `V` (`L_s^# V = V`), and in particular `Lsharp (drho s) ∈ V`.
   - **Part A (iii) (`PartA3GapMonotonicity`):**
     Establishes pointwise and exact lattice-infimum/supremum monotonicity under `V ≤ W`:
     `Δ_W ≤ Δ_V` (hence `gap(-L|_V) ≥ gap(-L|_W) ≥ λ_*`) and `h_V ≤ h_W` (guarded against
     empty-set `sInf ∅ = 0` / `sSup ∅ = 0` junk by `V ≠ ⊥` and explicit bounds on `W`).

2. **Part B — Restricted Directional-Gap Grönwall, `O(1/T^2)` Remainder, and Driven-Relaxation Kernel:**
   - **Part B (i) (`PartB1Gronwall`):** Restricted moving-norm differential Grönwall contraction
     `Real.sqrt (φ s) ≤ Real.exp (-(T * Δ_V - h_V) * (s - r)) * Real.sqrt (φ r)` (and squared form).
   - **Part B (ii) (`PartB2Remainder`):** Exact integrated remainder bound
     `rem ≤ (D_V / T) * ((1 - Real.exp (-(T * Δ_V - h_V) * s)) / (T * Δ_V - h_V))`, together with
     the explicit `O(1 / (T ^ 2 * Δ_V))` threshold bound `rem ≤ (2 * D_V) / (T ^ 2 * Δ_V)` whenever
     `2 * max h_V 0 ≤ T * Δ_V`.
   - **Part B (iii) (`PartB3DrivenKernel`):** Half-gap driven-relaxation kernel comparison
     `D_V * Real.exp (-(T * Δ_V - h_V) * (s - r)) ≤ D_V * Real.exp (-Δ_V * T * (s - r) / 2)`
     matching Eq. `eq:transportSecondOrderError` with `k_N(t) = D_V * exp (-Δ_V * t / 2)`.
-/

open scoped Matrix
open intervalIntegral

namespace QIMP.DirectionalGap

noncomputable section

/-- The complex vector subspace of traceless `d × d` matrices `{X : Matrix (Fin d) (Fin d) ℂ | X.trace = 0}`,
    defined canonically as the kernel of `Matrix.traceLinearMap (Fin d) ℂ ℂ`. -/
def tracelessSubmodule (d : ℕ) : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ) :=
  LinearMap.ker (Matrix.traceLinearMap (Fin d) ℂ ℂ)

/-- The minimal common `L`-invariant traceless subspace `V` containing all stationary-state
    tangents `drho s` for `s ∈ [0, 1]`, defined as the exact infimum in the complete lattice
    of complex submodules of `Matrix (Fin d) (Fin d) ℂ`. -/
def minimalInvariantSubspace {d : ℕ}
    (L : ℝ → (Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ))
    (drho : ℝ → Matrix (Fin d) (Fin d) ℂ) :
    Submodule ℂ (Matrix (Fin d) (Fin d) ℂ) :=
  sInf {W : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ) |
    W ≤ tracelessSubmodule d ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, drho s ∈ W) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ X ∈ W, L s X ∈ W)}

/-- The set of Rayleigh-quotient (or norm-growth quotient) values over `s ∈ [0, 1]` and
    nonzero operators `X ∈ U \ {0}` in a complex matrix submodule `U`. -/
def rayleighValues {d : ℕ} (U : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ))
    (rayleigh : ℝ → Matrix (Fin d) (Fin d) ℂ → ℝ) : Set ℝ :=
  {r : ℝ | ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ X : Matrix (Fin d) (Fin d) ℂ,
    X ∈ U ∧ X ≠ 0 ∧ r = rayleigh s X}

/-- Directional spectral gap `Δ_U := inf_{s ∈ [0, 1], 0 ≠ X ∈ U} rayleigh s X` on a submodule `U`.
    Guarded against empty-set junk (`sInf ∅ = 0`) whenever `U ≠ ⊥` and `rayleigh` is bounded below on `U`. -/
def directionalGap {d : ℕ} (U : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ))
    (rayleigh : ℝ → Matrix (Fin d) (Fin d) ℂ → ℝ) : ℝ :=
  sInf (rayleighValues U rayleigh)

/-- Directional moving-norm growth rate `h_U := sup_{s ∈ [0, 1], 0 ≠ X ∈ U} growth s X` on a submodule `U`.
    Guarded against empty-set junk (`sSup ∅ = 0`) whenever `U ≠ ⊥` and `growth` is bounded above on `U`. -/
def directionalGrowth {d : ℕ} (U : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ))
    (growth : ℝ → Matrix (Fin d) (Fin d) ℂ → ℝ) : ℝ :=
  sSup (rayleighValues U growth)

/-- Standard Hilbert–Schmidt Rayleigh quotient of `-L s`:
    `X ↦ -Re(Tr[X† L_s(X)]) / Re(Tr[X† X])`, which coincides identically with the KMS–Fisher
    Rayleigh quotient at the maximally mixed state `ρ = (1/d) I`. -/
def hsRayleigh {d : ℕ}
    (L : ℝ → (Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ))
    (s : ℝ) (X : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  (-((Xᴴ * L s X).trace).re) / ((Xᴴ * X).trace).re

/-- Pauli-Z matrix `σ_z = diag(1, -1)` in `Matrix (Fin 2) (Fin 2) ℂ`. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(1 : ℂ), 0; 0, -1]

/-- Off-diagonal coherence basis matrix `|0⟩⟨1|` in `Matrix (Fin 2) (Fin 2) ℂ`. -/
def ket0Bra1 : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(0 : ℂ), 1; 0, 0]

/-- Off-diagonal coherence basis matrix `|1⟩⟨0|` in `Matrix (Fin 2) (Fin 2) ℂ`. -/
def ket1Bra0 : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(0 : ℂ), 0; 1, 0]

/-- Part A (i) — Minimal common invariant traceless subspace `V = minimalInvariantSubspace L drho`:
    proves `V ≤ tracelessSubmodule d`, `drho s ∈ V`, `L s`-invariance of `V` for all `s ∈ [0, 1]`,
    and universal minimality `V ≤ W` for every common `L`-invariant subspace `W` containing `drho`. -/
def PartA1MinimalInvariant : Prop :=
  ∀ (d : ℕ)
    (L : ℝ → (Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ))
    (drho : ℝ → Matrix (Fin d) (Fin d) ℂ),
    (∀ s ∈ Set.Icc (0 : ℝ) 1, (drho s).trace = 0) →
    (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ X ∈ tracelessSubmodule d, L s X ∈ tracelessSubmodule d) →
    let V := minimalInvariantSubspace L drho;
    V ≤ tracelessSubmodule d ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, drho s ∈ V) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ X ∈ V, L s X ∈ V) ∧
    (∀ W : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ),
      (∀ s ∈ Set.Icc (0 : ℝ) 1, drho s ∈ W) →
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ X ∈ W, L s X ∈ W) →
      V ≤ W)

/-- Part A (ii) — Finite-dimensional bijectivity of `L s` and exact Drazin invariance `L_s^# V = V`:
    for any `s ∈ [0, 1]`, if `L s` is injective on `tracelessSubmodule d` and `Lsharp` is its
    linear inverse on `tracelessSubmodule d` preserving `tracelessSubmodule d`, then on
    `V = minimalInvariantSubspace L drho`:
    - `L s` restricts to a bijection `V → V` (`L_s V = V`, genuinely using finite-dimensionality of
      `Matrix (Fin d) (Fin d) ℂ`),
    - `Lsharp` maps `V` onto `V` (`∀ X ∈ V, Lsharp X ∈ V` and `∀ Y ∈ V, ∃ X ∈ V, Lsharp X = Y`),
    - and in particular the first-order adiabatic response `Lsharp (drho s)` lies in `V`. -/
def PartA2DrazinInvariance : Prop :=
  ∀ (d : ℕ)
    (L : ℝ → (Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ))
    (drho : ℝ → Matrix (Fin d) (Fin d) ℂ)
    (s : ℝ)
    (Lsharp : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ),
    (∀ u ∈ Set.Icc (0 : ℝ) 1, (drho u).trace = 0) →
    (∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ X ∈ tracelessSubmodule d, L u X ∈ tracelessSubmodule d) →
    s ∈ Set.Icc (0 : ℝ) 1 →
    (∀ X ∈ tracelessSubmodule d, L s X = 0 → X = 0) →
    (∀ X ∈ tracelessSubmodule d, L s (Lsharp X) = X ∧ Lsharp (L s X) = X) →
    (∀ X ∈ tracelessSubmodule d, Lsharp X ∈ tracelessSubmodule d) →
    let V := minimalInvariantSubspace L drho;
    (∀ X ∈ V, L s X = 0 → X = 0) ∧
    (∀ Y ∈ V, ∃ X ∈ V, L s X = Y) ∧
    (∀ X ∈ V, Lsharp X ∈ V) ∧
    (∀ Y ∈ V, ∃ X ∈ V, Lsharp X = Y) ∧
    Lsharp (drho s) ∈ V

/-- Part A (iii) — Spectral-gap and norm-growth monotonicity under subspace inclusion `V ≤ W`:
    1. Single-time pointwise monotonicity: `gapW ≤ rayleigh X` on `W \ {0}` implies the same on `V \ {0}`.
    2. Exact directional-gap infimum monotonicity (`Δ_W ≤ Δ_V` and `gapW ≤ Δ_V`, guarded by `V ≠ ⊥`).
    3. Exact directional growth-rate supremum monotonicity (`h_V ≤ h_W` and `h_V ≤ hW`, guarded by `V ≠ ⊥`). -/
def PartA3GapMonotonicity : Prop :=
  (∀ (d : ℕ)
    (V W : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ))
    (rayleigh : Matrix (Fin d) (Fin d) ℂ → ℝ)
    (gapW : ℝ),
    V ≤ W →
    (∀ X ∈ W, X ≠ 0 → gapW ≤ rayleigh X) →
    (∀ X ∈ V, X ≠ 0 → gapW ≤ rayleigh X)) ∧
  (∀ (d : ℕ)
    (V W : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ))
    (rayleigh : ℝ → Matrix (Fin d) (Fin d) ℂ → ℝ)
    (gapW : ℝ),
    V ≤ W →
    V ≠ ⊥ →
    (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ X ∈ W, X ≠ 0 → gapW ≤ rayleigh s X) →
    (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ X ∈ V, X ≠ 0 → gapW ≤ rayleigh s X) ∧
    gapW ≤ directionalGap V rayleigh ∧
    directionalGap W rayleigh ≤ directionalGap V rayleigh) ∧
  (∀ (d : ℕ)
    (V W : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ))
    (growth : ℝ → Matrix (Fin d) (Fin d) ℂ → ℝ)
    (hW : ℝ),
    V ≤ W →
    V ≠ ⊥ →
    (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ X ∈ W, X ≠ 0 → growth s X ≤ hW) →
    (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ X ∈ V, X ≠ 0 → growth s X ≤ hW) ∧
    directionalGrowth V growth ≤ hW ∧
    directionalGrowth V growth ≤ directionalGrowth W growth)

/-- Part B (i) — Restricted directional-gap moving-norm differential Grönwall contraction on `V`:
    for `T > 0`, `Δ_V > 0`, `h_V < T * Δ_V`, `0 ≤ r ≤ s ≤ 1`, and `φ, φ' : ℝ → ℝ` modeling
    `u ↦ ‖U_T(u, r) X‖_{u,F}^2` for `X ∈ V`, proves exponential contraction of both `φ` and
    `Real.sqrt ∘ φ` at rate `T * Δ_V - h_V`. -/
def PartB1Gronwall : Prop :=
  ∀ (T Δ_V h_V r s : ℝ) (φ φ' : ℝ → ℝ),
    0 < T →
    0 < Δ_V →
    h_V < T * Δ_V →
    0 ≤ r →
    r ≤ s →
    s ≤ 1 →
    ContinuousOn φ (Set.Icc r s) →
    (∀ u ∈ Set.Icc r s, 0 ≤ φ u) →
    (∀ u ∈ Set.Ioo r s, HasDerivAt φ (φ' u) u) →
    (∀ u ∈ Set.Ioo r s, φ' u ≤ -2 * (T * Δ_V - h_V) * φ u) →
    φ s ≤ Real.exp (-2 * (T * Δ_V - h_V) * (s - r)) * φ r ∧
    Real.sqrt (φ s) ≤ Real.exp (-(T * Δ_V - h_V) * (s - r)) * Real.sqrt (φ r)

/-- Part B (ii) — Exact directional-gap `O(1/T^2)` remainder bound:
    for `T > 0`, `Δ_V > 0`, `h_V < T * Δ_V`, `D_V ≥ 0`, and `s ∈ [0, 1]`, establishes the exact
    integrated remainder bound and its `2 * D_V / (T ^ 2 * Δ_V)` threshold bound whenever
    `2 * max h_V 0 ≤ T * Δ_V`. -/
def PartB2Remainder : Prop :=
  ∀ (T Δ_V h_V D_V s rem : ℝ),
    0 < T →
    0 < Δ_V →
    h_V < T * Δ_V →
    0 ≤ D_V →
    s ∈ Set.Icc (0 : ℝ) 1 →
    rem ≤ (1 / T) * ∫ r in (0 : ℝ)..s, D_V * Real.exp (-(T * Δ_V - h_V) * (s - r)) →
    rem ≤ (D_V / T) *
            ((1 - Real.exp (-(T * Δ_V - h_V) * s)) / (T * Δ_V - h_V)) ∧
    (2 * max h_V 0 ≤ T * Δ_V → rem ≤ (2 * D_V) / (T ^ 2 * Δ_V))

/-- Part B (iii) — Directional-gap half-rate driven-relaxation kernel comparison
    (matching Eq. `eq:transportSecondOrderError` with `k_N(t) = D_V * exp (-Δ_V * t / 2)`):
    for `T > 0`, `Δ_V > 0`, `2 * max h_V 0 ≤ T * Δ_V`, `D_V ≥ 0`, and `0 ≤ r ≤ s ≤ 1`:
    `D_V * Real.exp (-(T * Δ_V - h_V) * (s - r)) ≤ D_V * Real.exp (-Δ_V * T * (s - r) / 2)`. -/
def PartB3DrivenKernel : Prop :=
  ∀ (T Δ_V h_V D_V r s : ℝ),
    0 < T →
    0 < Δ_V →
    2 * max h_V 0 ≤ T * Δ_V →
    0 ≤ D_V →
    0 ≤ r →
    r ≤ s →
    s ≤ 1 →
    D_V * Real.exp (-(T * Δ_V - h_V) * (s - r)) ≤
      D_V * Real.exp (-Δ_V * T * (s - r) / 2)

/-- Combined locked target proposition for Section `sec:directional-gap` (Parts A and B). -/
def TargetProp : Prop :=
  PartA1MinimalInvariant ∧
  PartA2DrazinInvariance ∧
  PartA3GapMonotonicity ∧
  PartB1Gronwall ∧
  PartB2Remainder ∧
  PartB3DrivenKernel

/-- Mandatory non-vacuity witness obligation on `Fin 2`:
    exhibits a genuinely non-trivial `2 × 2` complex matrix instance directly manifesting the
    spectral and norm-growth separation (`λ_global ≪ Δ_V` and `h_V < h_global`) of Section
    `sec:directional-gap`:
    - `W = Submodule.span ℂ {pauliZ}` is the 1D diagonal traceless subspace, strictly smaller than
      the 3D traceless space `tracelessSubmodule 2` (witnessed by `|0⟩⟨1|, |1⟩⟨0| ∈ tracelessSubmodule 2 \ W`);
    - `L : ℝ → (Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)` is a genuinely
      time-dependent (`L 0 ≠ L 1`), trace-annihilating diagonal dissipative linear operator family
      with nonzero traceless tangent `drho s` such that `minimalInvariantSubspace L drho = W ≠ ⊥`;
    - `L s` has a tiny global gap `lam_global = 1 / 100` on off-diagonals (`|0⟩⟨1|`, `|1⟩⟨0|`)
      and an `O(1)` directional gap `Δ_V = 1` on `V = span {σ_z}`, with exact Drazin inverse `Lsharp`;
    - `growth : ℝ → Matrix (Fin 2) (Fin 2) ℂ → ℝ` genuinely inhabits the 3rd conjunct
      (`directionalGrowth`) of `PartA3GapMonotonicity`, bounded above on `tracelessSubmodule 2`
      by `h_global`, with
      `directionalGrowth V growth = h_V < directionalGrowth (tracelessSubmodule 2) growth ≤ h_global`,
      directly linking `h_V` in Part A to `h_V` in Part B;
    - Simultaneously inhabits Part B in the exact intermediate adiabatic regime where the global-gap
      threshold FAILS (`T * lam_global < h_V`) while the directional-gap threshold SUCCEEDS
      (`2 * max h_V 0 ≤ T * Δ_V`), with `h_V > 0`, `D_V > 0`, `rem > 0`, and explicit moving-norm
      solution `φ u = Real.exp (-2 * (T * Δ_V - h_V) * (u - r))` on `[0, 1]`. -/
def WitnessProp : Prop :=
  ∃ (L : ℝ → (Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ))
    (drho : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (Lsharp : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (W : Submodule ℂ (Matrix (Fin 2) (Fin 2) ℂ))
    (growth : ℝ → Matrix (Fin 2) (Fin 2) ℂ → ℝ)
    (T lam_global Δ_V h_V h_global D_V r s rem : ℝ)
    (φ φ' : ℝ → ℝ),
    -- 1D diagonal traceless subspace W = span {σ_z} strictly inside 3D tracelessSubmodule 2
    W = Submodule.span ℂ ({pauliZ} : Set (Matrix (Fin 2) (Fin 2) ℂ)) ∧
    W < tracelessSubmodule 2 ∧
    ket0Bra1 ∈ tracelessSubmodule 2 ∧
    ket0Bra1 ∉ W ∧
    ket1Bra0 ∈ tracelessSubmodule 2 ∧
    ket1Bra0 ∉ W ∧
    -- Time-dependent trace-annihilating diagonal linear operator L s and nonzero traceless drho s
    L 0 ≠ L 1 ∧
    (∀ u ∈ Set.Icc (0 : ℝ) 1, (drho u).trace = 0 ∧ drho u ≠ 0) ∧
    (∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ X : Matrix (Fin 2) (Fin 2) ℂ, (L u X).trace = 0) ∧
    (∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ X ∈ tracelessSubmodule 2, L u X ∈ tracelessSubmodule 2) ∧
    (∀ u ∈ Set.Icc (0 : ℝ) 1, L u pauliZ = -pauliZ) ∧
    (∀ u ∈ Set.Icc (0 : ℝ) 1, L u ket0Bra1 = (-(1 / 100 : ℂ)) • ket0Bra1) ∧
    (∀ u ∈ Set.Icc (0 : ℝ) 1, L u ket1Bra0 = (-(1 / 100 : ℂ)) • ket1Bra0) ∧
    -- Minimal invariant subspace V coincides with W = span {σ_z} and is nontrivial
    minimalInvariantSubspace L drho = W ∧
    minimalInvariantSubspace L drho ≠ ⊥ ∧
    -- Part A (ii) Drazin inverse hypotheses on tracelessSubmodule 2
    (∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ X ∈ tracelessSubmodule 2, L u X = 0 → X = 0) ∧
    (∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ X ∈ tracelessSubmodule 2,
      L u (Lsharp X) = X ∧ Lsharp (L u X) = X) ∧
    (∀ X ∈ tracelessSubmodule 2, Lsharp X ∈ tracelessSubmodule 2) ∧
    -- Spectral gap separation: λ_global = 1/100 ≪ Δ_V = 1
    lam_global = 1 / 100 ∧
    Δ_V = 1 ∧
    lam_global < Δ_V ∧
    (∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ X ∈ tracelessSubmodule 2, X ≠ 0 →
      lam_global ≤ hsRayleigh L u X) ∧
    (∀ u ∈ Set.Icc (0 : ℝ) 1, hsRayleigh L u ket0Bra1 = lam_global) ∧
    (∀ u ∈ Set.Icc (0 : ℝ) 1, hsRayleigh L u ket1Bra0 = lam_global) ∧
    (∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ X ∈ minimalInvariantSubspace L drho, X ≠ 0 →
      Δ_V ≤ hsRayleigh L u X) ∧
    (∀ u ∈ Set.Icc (0 : ℝ) 1, hsRayleigh L u pauliZ = Δ_V) ∧
    directionalGap (tracelessSubmodule 2) (hsRayleigh L) = lam_global ∧
    directionalGap (minimalInvariantSubspace L drho) (hsRayleigh L) = Δ_V ∧
    -- Directional moving-norm growth-rate witness (PartA3 conjunct 3, linking Part A h_V to Part B)
    (∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ X ∈ tracelessSubmodule 2, X ≠ 0 → growth u X ≤ h_global) ∧
    BddAbove (rayleighValues (tracelessSubmodule 2) growth) ∧
    directionalGrowth (minimalInvariantSubspace L drho) growth = h_V ∧
    directionalGrowth (minimalInvariantSubspace L drho) growth ≤
      directionalGrowth (tracelessSubmodule 2) growth ∧
    directionalGrowth (minimalInvariantSubspace L drho) growth <
      directionalGrowth (tracelessSubmodule 2) growth ∧
    directionalGrowth (tracelessSubmodule 2) growth ≤ h_global ∧
    -- Part B intermediate adiabatic regime: global threshold fails, directional threshold succeeds
    0 < T ∧
    0 < h_V ∧
    0 < D_V ∧
    T * lam_global < h_V ∧
    h_V < T * Δ_V ∧
    2 * max h_V 0 ≤ T * Δ_V ∧
    r = 0 ∧
    s = 1 ∧
    s ∈ Set.Icc (0 : ℝ) 1 ∧
    (∀ u : ℝ, φ u = Real.exp (-2 * (T * Δ_V - h_V) * (u - r))) ∧
    ContinuousOn φ (Set.Icc r s) ∧
    (∀ u ∈ Set.Icc r s, 0 ≤ φ u) ∧
    (∀ u ∈ Set.Ioo r s, HasDerivAt φ (φ' u) u) ∧
    (∀ u ∈ Set.Ioo r s, φ' u ≤ -2 * (T * Δ_V - h_V) * φ u) ∧
    0 < rem ∧
    rem ≤ (1 / T) * ∫ u in (0 : ℝ)..s, D_V * Real.exp (-(T * Δ_V - h_V) * (s - u))

end

end QIMP.DirectionalGap
