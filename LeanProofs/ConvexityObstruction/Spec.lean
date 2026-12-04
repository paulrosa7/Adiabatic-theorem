import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Complex.Abs

/-!
# Locked Specification: Remark `rem:convexity-obstruction` (Convexity Obstruction for Trace-Ball Local Basins)

Formalizes Remark `rem:convexity-obstruction` from Rosa-Ruiz, Scandi, Alhambra
(*Adiabatic theorem for open systems*, Section 5.2):

Any local or global trace-ball basin mixing condition of radius `η₀ ∈ (0, 2)` around a
stationary state `ρ` collapses by linearity of the dynamical map `E` (representing `e^{t ℒ_s}`)
to unrestricted mixing over all density matrices `σ_tilde`, at the cost of the constant factor
`2 / η₀`, via the convex mixture `σ = (1 - η₀ / 2) ρ + (η₀ / 2) σ_tilde`.
-/

open scoped ComplexOrder

namespace QIMP.ConvexityObstruction

/-- A finite-dimensional quantum density matrix on `ℂ^d`: positive semidefinite
(which in Mathlib bundles `Matrix.IsHermitian`) and unit trace. -/
structure DensityMatrix (d : ℕ) where
  mat : Matrix (Fin d) (Fin d) ℂ
  posSemidef : mat.PosSemidef
  trace_eq_one : mat.trace = 1

/-- Locked target proposition (`rem:convexity-obstruction`):
For every finite dimension `d : ℕ`, stationary state `ρ : DensityMatrix d`, linear superoperator
`E : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ` fixing `ρ`, positively homogeneous
functional `dist : Matrix (Fin d) (Fin d) ℂ → ℝ` with state-space diameter at most `2` (covering
both global trace distance `‖σ₁ - σ₂‖₁ ≤ 2` and every local trace distance
`sup_x ‖Tr_{B_{R₀}(x)^c}(σ₁ - σ₂)‖₁ ≤ 2`), observable `O`, radius `η₀ ∈ (0, 2)`, and non-negative
bound `bound` (representing `‖O_A‖_∞ * φ_A(t)`):

If the ball-restricted mixing hypothesis holds:
  `∀ σ : DensityMatrix d, dist (σ.mat - ρ.mat) ≤ η₀ → Complex.abs ((O * (E σ.mat - ρ.mat)).trace) ≤ bound`,
then for EVERY unrestricted density matrix `σ_tilde : DensityMatrix d`, there exists a valid
density matrix `σ : DensityMatrix d` such that:
- **(a) Convex mixture validity:** `σ.mat = ((1 - η₀ / 2 : ℝ) : ℂ) • ρ.mat + ((η₀ / 2 : ℝ) : ℂ) • σ_tilde.mat`,
- **(b) Ball membership:** `dist (σ.mat - ρ.mat) ≤ η₀`,
- **(c) Linearity identity:** `E σ.mat - ρ.mat = ((η₀ / 2 : ℝ) : ℂ) • (E σ_tilde.mat - ρ.mat)`,
- **(d) Collapse to unrestricted mixing:** `Complex.abs ((O * (E σ_tilde.mat - ρ.mat)).trace) ≤ (2 / η₀) * bound`. -/
def TargetProp : Prop :=
  ∀ (d : ℕ)
    (ρ : DensityMatrix d)
    (E : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ)
    (dist : Matrix (Fin d) (Fin d) ℂ → ℝ)
    (O : Matrix (Fin d) (Fin d) ℂ)
    (η₀ bound : ℝ),
    E ρ.mat = ρ.mat →
    (∀ (c : ℝ) (X : Matrix (Fin d) (Fin d) ℂ), 0 ≤ c → dist ((c : ℂ) • X) = c * dist X) →
    (∀ (σ₁ σ₂ : DensityMatrix d), dist (σ₁.mat - σ₂.mat) ≤ 2) →
    0 < η₀ →
    η₀ < 2 →
    0 ≤ bound →
    (∀ (σ : DensityMatrix d),
      dist (σ.mat - ρ.mat) ≤ η₀ →
      Complex.abs ((O * (E σ.mat - ρ.mat)).trace) ≤ bound) →
    ∀ (σ_tilde : DensityMatrix d),
      ∃ (σ : DensityMatrix d),
        σ.mat = ((1 - η₀ / 2 : ℝ) : ℂ) • ρ.mat + ((η₀ / 2 : ℝ) : ℂ) • σ_tilde.mat ∧
        dist (σ.mat - ρ.mat) ≤ η₀ ∧
        E σ.mat - ρ.mat = ((η₀ / 2 : ℝ) : ℂ) • (E σ_tilde.mat - ρ.mat) ∧
        Complex.abs ((O * (E σ_tilde.mat - ρ.mat)).trace) ≤ (2 / η₀) * bound

/-- Mandatory non-vacuity witness obligation: exhibits a genuinely non-trivial `d = 2` qubit
instance satisfying every hypothesis of `TargetProp`:
- Maximally mixed stationary state `ρ = (1/2) I₂` and pure state `σ_tilde = |0⟩⟨0|` (`ρ ≠ σ_tilde`);
- Non-identity qubit depolarizing channel `E X = (1/2) (X.trace • ρ + X)` fixing `ρ`
  (`E σ_tilde.mat ≠ σ_tilde.mat`);
- Non-zero Pauli-Z observable `O = σ_z = diag(1, -1)`;
- Radius `η₀ = 1/2 ∈ (0, 2)` and strictly positive `bound > 0`;
- Genuine non-negative subadditive positively homogeneous seminorm `dist` of state-space
  diameter `≤ 2` such that `σ_tilde` lies strictly outside the `η₀`-ball
  (`η₀ < dist (σ_tilde.mat - ρ.mat)`) and strictly exceeds the ball-restricted mixing bound
  (`bound < Complex.abs ((O * (E σ_tilde.mat - ρ.mat)).trace)`), while every density matrix
  inside the `η₀`-ball satisfies the bound. -/
def WitnessProp : Prop :=
  ∃ (ρ σ_tilde : DensityMatrix 2)
    (E : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (dist : Matrix (Fin 2) (Fin 2) ℂ → ℝ)
    (O : Matrix (Fin 2) (Fin 2) ℂ)
    (η₀ bound : ℝ),
    ρ.mat = ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
    σ_tilde.mat = Matrix.diagonal ![(1 : ℂ), 0] ∧
    ρ ≠ σ_tilde ∧
    (∀ X : Matrix (Fin 2) (Fin 2) ℂ, E X = ((1 / 2 : ℝ) : ℂ) • (X.trace • ρ.mat + X)) ∧
    E ρ.mat = ρ.mat ∧
    E σ_tilde.mat ≠ σ_tilde.mat ∧
    O = Matrix.diagonal ![(1 : ℂ), -1] ∧
    O ≠ 0 ∧
    η₀ = 1 / 2 ∧
    0 < η₀ ∧
    η₀ < 2 ∧
    0 < bound ∧
    (∀ X : Matrix (Fin 2) (Fin 2) ℂ, 0 ≤ dist X) ∧
    (∀ X Y : Matrix (Fin 2) (Fin 2) ℂ, dist (X + Y) ≤ dist X + dist Y) ∧
    (∀ (c : ℝ) (X : Matrix (Fin 2) (Fin 2) ℂ), 0 ≤ c → dist ((c : ℂ) • X) = c * dist X) ∧
    (∀ (σ₁ σ₂ : DensityMatrix 2), dist (σ₁.mat - σ₂.mat) ≤ 2) ∧
    η₀ < dist (σ_tilde.mat - ρ.mat) ∧
    bound < Complex.abs ((O * (E σ_tilde.mat - ρ.mat)).trace) ∧
    (∀ (σ : DensityMatrix 2),
      dist (σ.mat - ρ.mat) ≤ η₀ →
      Complex.abs ((O * (E σ.mat - ρ.mat)).trace) ≤ bound)

end QIMP.ConvexityObstruction
