import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Spectrum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.MeasureTheory.Integral.IntervalIntegral

/-!
# Locked Specification: Lemma `lem:exact-hs` (Exact control of `h_s` in KMS–Fisher norm)

Formalizes all four mathematical claims of Lemma `lem:exact-hs` from Rosa-Ruiz, Scandi, Alhambra
(*Adiabatic theorem for open systems*, Section 1) on genuine finite-dimensional complex matrix
algebras `Matrix (Fin d) (Fin d) ℂ`:

- **Part (a):** Hermitian symmetry of `M := A * D * A` (`M_s = ρ_s^{1/4} (∂_s ρ_s^{-1/2}) ρ_s^{1/4}`).
- **Part (b):** Exact trace identity
  `Tr[X† D X B² + X† B² X D] = Tr[(Y† Y + Y Y†) M]` with `Y := B * X * B`,
  together with `Tr[X† B² X B²] = Tr[Y† Y] = Tr[Y Y†]`.
- **Part (c):** Spectral upper bound (`≤ λ_max(M)`), exact attainability at every eigenvalue
  (in particular at `λ_max(M)`), strict positivity of `Tr[Y† Y]` on `X ≠ 0`, traceless Rayleigh
  quotient bound (`h_s ≤ λ_max(M)`), and Hilbert-space operator-norm bound
  (`λ_max(M) ≤ ‖M‖_∞`).
- **Part (d):** Inverse-derivative algebraic identity (`dR = -(R * dS * R)` and
  `A * dR * A = -(B * dS * B)`), Gibbs Duhamel integral shift (`τ = u - 1/4`), and commuting
  Gibbs reduction (`∫_{-1/4}^{1/4} ρ^{-τ} C ρ^τ dτ = (1/2) C`).
-/

open scoped Matrix
open intervalIntegral

namespace QIMP.ExactHs

/-- The symmetrized generator `M_s := ρ_s^{1/4} (∂_s ρ_s^{-1/2}) ρ_s^{1/4}`, represented
    algebraically as `A * D * A`. -/
noncomputable def generatorM {d : ℕ} (A D : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  A * D * A

/-- Exact maximum eigenvalue `λ_max(M)` of a Hermitian matrix `M : Matrix (Fin d) (Fin d) ℂ`
    with `0 < d`, defined via `Finset.univ.sup'` over Mathlib's `Matrix.IsHermitian.eigenvalues`. -/
noncomputable def maxEigenvalue {d : ℕ} (hd : 0 < d) {M : Matrix (Fin d) (Fin d) ℂ}
    (hM : M.IsHermitian) : ℝ :=
  (Finset.univ : Finset (Fin d)).sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ hM.eigenvalues

/-- Entrywise interval integral of a matrix-valued function `f : ℝ → Matrix (Fin d) (Fin d) ℂ`
    over `[a, b]`. On finite-dimensional `Matrix (Fin d) (Fin d) ℂ`, this coincides identically
    with the Bochner integral without requiring a choice of scoped matrix norm instance. -/
noncomputable def matIntervalIntegral {d : ℕ} (f : ℝ → Matrix (Fin d) (Fin d) ℂ) (a b : ℝ) :
    Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun (i j : Fin d) => ∫ τ in a..b, f τ i j

/-- Part (a): Hermitian symmetry of `M := A * D * A` whenever `A` and `D` are Hermitian. -/
def PartA_Hermitian : Prop :=
  ∀ (d : ℕ) (A D : Matrix (Fin d) (Fin d) ℂ),
    A.IsHermitian →
    D.IsHermitian →
    (generatorM A D).IsHermitian

/-- Part (b): Exact trace identity for `∂_s ‖X‖_{s,F}^2` and KMS–Fisher squared norm
    `‖X‖_{s,F}^2 = Tr[Y† Y] = Tr[Y Y†]`, where `Y := B * X * B`. -/
def PartB_TraceIdentity : Prop :=
  ∀ (d : ℕ) (A B D X : Matrix (Fin d) (Fin d) ℂ),
    A.IsHermitian →
    B.IsHermitian →
    D.IsHermitian →
    A * B = 1 →
    B * A = 1 →
    let M := generatorM A D;
    let Y := B * X * B;
    ((Xᴴ * D * X * (B * B)) + (Xᴴ * (B * B) * X * D)).trace =
      ((Yᴴ * Y + Y * Yᴴ) * M).trace ∧
    (Xᴴ * (B * B) * X * (B * B)).trace = (Yᴴ * Y).trace ∧
    (Yᴴ * Y).trace = (Y * Yᴴ).trace

/-- Part (c): Spectral upper bound, exact attainability at every eigenvalue (and at `λ_max(M)`),
    strict positivity of `Tr[Y† Y]` on nonzero `X`, traceless Rayleigh quotient bound
    (`h_s ≤ λ_max(M)`), and Hilbert-space operator-norm bound (`λ_max(M) ≤ ‖M‖_∞`). -/
def PartC_SpectralBound : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (A B D : Matrix (Fin d) (Fin d) ℂ),
    A.IsHermitian →
    B.IsHermitian →
    D.IsHermitian →
    A * B = 1 →
    B * A = 1 →
    ∀ (hM : (generatorM A D).IsHermitian),
      let M := generatorM A D;
      let lamMax := maxEigenvalue (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hd) hM;
      (∀ i : Fin d, hM.eigenvalues i ≤ lamMax) ∧
      (∃ i₀ : Fin d, lamMax = hM.eigenvalues i₀) ∧
      (∀ X : Matrix (Fin d) (Fin d) ℂ,
        X ≠ 0 → 0 < (((B * X * B)ᴴ * (B * X * B)).trace).re) ∧
      (∀ (lam : ℝ), (∀ i : Fin d, hM.eigenvalues i ≤ lam) →
        ∀ (X : Matrix (Fin d) (Fin d) ℂ),
          let Y := B * X * B;
          (((Yᴴ * Y + Y * Yᴴ) * M).trace).re ≤ 2 * lam * ((Yᴴ * Y).trace).re) ∧
      (∀ (lam : ℝ) (i₀ : Fin d), lam = hM.eigenvalues i₀ →
        ∃ (X : Matrix (Fin d) (Fin d) ℂ),
          let Y := B * X * B;
          X ≠ 0 ∧
          0 < ((Yᴴ * Y).trace).re ∧
          (((Yᴴ * Y + Y * Yᴴ) * M).trace).re = 2 * lam * ((Yᴴ * Y).trace).re) ∧
      (∀ (lam : ℝ), (∀ i : Fin d, hM.eigenvalues i ≤ lam) →
        ∀ (X : Matrix (Fin d) (Fin d) ℂ),
          X ≠ 0 →
          X.trace = 0 →
          let Y := B * X * B;
          (((Yᴴ * Y + Y * Yᴴ) * M).trace).re / (2 * ((Yᴴ * Y).trace).re) ≤ lam) ∧
      lamMax ≤ ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) M‖

/-- Part (d1): Inverse-derivative algebraic identity. Differentiating `S * R = 1`
    (`ρ_s^{1/2} ρ_s^{-1/2} = I`) gives `dR = -(R * dS * R)`, and with `S = A * A`, `R = B * B`
    (`A * B = B * A = 1`), `A * dR * A = -(B * dS * B)`. -/
def PartD1_InverseDeriv : Prop :=
  (∀ (d : ℕ) (S R dS dR : Matrix (Fin d) (Fin d) ℂ),
    S * R = 1 →
    dS * R + S * dR = 0 →
    dR = -(R * dS * R)) ∧
  (∀ (d : ℕ) (A B dS dR : Matrix (Fin d) (Fin d) ℂ),
    A * B = 1 →
    B * A = 1 →
    dS * (B * B) + (A * A) * dR = 0 →
    dR = -((B * B) * dS * (B * B)) ∧
    A * dR * A = -(B * dS * B))

/-- Part (d2): Gibbs Duhamel shift (`τ = u - 1/4`) and commuting Gibbs reduction.
    1. For a continuous one-parameter group `E : ℝ → Matrix (Fin d) (Fin d) ℂ`
       modeling `t ↦ exp(t K_s)`, conjugating the `[0, 1/2]` Duhamel integral by `E (-1/4)`
       and shifting `τ = u - 1/4` yields the `[-1/4, 1/4]` representation of `M_s`.
    2. Whenever `rhoPow (-τ) * rhoPow τ = 1` and `C` commutes with `rhoPow (-τ)` on
       `[-1/4, 1/4]`, the integral reduces to `(1/2) • C`. -/
def PartD2_GibbsReduction : Prop :=
  (∀ (d : ℕ) (E : ℝ → Matrix (Fin d) (Fin d) ℂ) (dK : Matrix (Fin d) (Fin d) ℂ) (avg : ℂ),
    (∀ i j : Fin d, Continuous (fun t : ℝ => E t i j)) →
    (∀ a b : ℝ, E (a + b) = E a * E b) →
    E 0 = 1 →
    E (-1 / 4) *
      (-(((1 / 2 : ℂ) * avg) • E (1 / 2)) +
        matIntervalIntegral (fun u => E u * dK * E (1 / 2 - u)) 0 (1 / 2)) *
      E (-1 / 4) =
    matIntervalIntegral
      (fun τ => E τ * (dK - avg • (1 : Matrix (Fin d) (Fin d) ℂ)) * E (-τ))
      (-1 / 4) (1 / 4)) ∧
  (∀ (d : ℕ) (rhoPow : ℝ → Matrix (Fin d) (Fin d) ℂ) (C : Matrix (Fin d) (Fin d) ℂ),
    (∀ τ ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4), rhoPow (-τ) * rhoPow τ = 1) →
    (∀ τ ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4), rhoPow (-τ) * C = C * rhoPow (-τ)) →
    matIntervalIntegral (fun τ => rhoPow (-τ) * C * rhoPow τ) (-1 / 4) (1 / 4) =
      (1 / 2 : ℂ) • C)

/-- Combined locked target proposition bundling all four parts (a)–(d) of Lemma `lem:exact-hs`. -/
def TargetProp : Prop :=
  PartA_Hermitian ∧
  PartB_TraceIdentity ∧
  PartC_SpectralBound ∧
  PartD1_InverseDeriv ∧
  PartD2_GibbsReduction

/-- Mandatory non-vacuity witness obligation: exhibits a genuinely non-commuting `d = 2`
    full-rank Hermitian triple `(A, B, D)` (`A * B = B * A = 1`, `A * D ≠ D * A`),
    a nonzero traceless test operator `X` (`X ≠ 0`, `X.trace = 0`),
    nonzero inverse-derivative matrices `(dS, dR)` satisfying `dS * (B * B) + (A * A) * dR = 0`,
    and a non-trivial continuous one-parameter group `E : ℝ → Matrix (Fin 2) (Fin 2) ℂ`
    (`E 1 ≠ 1`) commuting with a nonzero matrix `C ≠ 0` on `[-1/4, 1/4]`. -/
def WitnessProp : Prop :=
  ∃ (A B D X dS dR C : Matrix (Fin 2) (Fin 2) ℂ)
    (E : ℝ → Matrix (Fin 2) (Fin 2) ℂ),
    A.IsHermitian ∧
    B.IsHermitian ∧
    D.IsHermitian ∧
    A * B = 1 ∧
    B * A = 1 ∧
    A * D ≠ D * A ∧
    X ≠ 0 ∧
    X.trace = 0 ∧
    dS ≠ 0 ∧
    dR ≠ 0 ∧
    dS * (B * B) + (A * A) * dR = 0 ∧
    (∀ i j : Fin 2, Continuous (fun t : ℝ => E t i j)) ∧
    (∀ a b : ℝ, E (a + b) = E a * E b) ∧
    E 0 = 1 ∧
    E 1 ≠ 1 ∧
    C ≠ 0 ∧
    (∀ τ ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4), E (-τ) * E τ = 1) ∧
    (∀ τ ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4), E (-τ) * C = C * E (-τ))

end QIMP.ExactHs
