import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Locked Specification: Proposition `prop:ps-stability`
(Pseudospectrum at $0 \Longleftrightarrow$ Global Static Stability of $\rho_s$)

Formalizes Proposition `prop:ps-stability` (Items 1, 2, 3) from Rosa-Ruiz, Scandi, Alhambra
(*Adiabatic theorem for open systems*, Section 7.1) unconditionally over finite-dimensional
complex matrix algebras `Matrix (Fin d) (Fin d) ℂ` (`2 ≤ d`).

## Structure
- **Core definitions**: `Mat d`, `opNormMat` (`‖·‖_∞`), `traceNorm` (`‖·‖₁` via exact dual
  variational form), `opNormTrace` (`‖·‖_{1→1}`), `opNormTraceSa` (`‖·|_{𝒯₀^{sa}}‖_{1→1}`),
  `IsDensityMatrix`, `IsTraceAnnihilating`, `IsHermiticityPreserving`, `gkslGenerator`,
  `IsGKSL`, `depolarizingGKSL`, `tracelessSubspace` (`𝒯₀`), `tracelessHermitian` (`𝒯₀^{sa}`),
  `PrimitiveLindbladian`, `drazinMap` (`ℒ_s♯`), and `reducedPseudospectrum` (`Λ_ε`).
- **Part 1 (`Part1_DistanceToSingularity`)**: Exact pseudospectral threshold at `0` equals
  `‖A⁻¹‖⁻¹` and equals the exact attained minimum norm of a singularizing perturbation `Δ`.
- **Part 2 (`Part2_StabilityBall`)**: Non-perturbative stability ball `‖E|_{𝒯₀}‖_{⋆→⋆} < ε₀⋆`
  giving a unique trace-1 stationary operator `ρ̃` obeying both Neumann stability bounds,
  Hermiticity preservation when `E` is Hermiticity-preserving, and uniqueness as a stationary
  density matrix whenever `ℒ_s + E` admits one (surgical repair of Item 2 documented in
  `SPEC_MAP.md`).
- **Part 3 (`Part3_GKSLSusceptibility`)**: Exact equivalence (within factor `2`) between the
  worst-case linear susceptibility of `ρ_s` under physical GKSL perturbations (`‖E‖_{1→1} ≤ 1`)
  and `(ε₀^{(1,sa)})⁻¹`, witnessed by depolarizing GKSL generators `depolarizingGKSL σ`.
- **Non-vacuity (`WitnessProp`)**: Concrete `d = 2` non-normal thermal amplitude-damping
  primitive Lindbladian (`ρ_s = diag(3/4, 1/4) > 0`, `ℒ(1) ≠ 0`) with concrete GKSL
  perturbation `E = (1/4) • depolarizingGKSL |0⟩⟨0|` strictly inside the stability ball.
-/

open scoped ComplexOrder Matrix

noncomputable section

namespace QIMP.PseudospectrumStability

/-- Complex `d × d` matrices representing bounded operators on `ℂ^d`. -/
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

/-- Operator (spectral / `ℓ² → ℓ²`) norm `‖B‖_∞` of a `d × d` complex matrix via the
canonical Mathlib star-algebra equivalence `Matrix.toEuclideanCLM`. -/
noncomputable def opNormMat {d : ℕ} (B : Mat d) : ℝ :=
  ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) B‖

/-- Exact Schatten-1 trace norm `‖X‖₁ = Tr(√(Xᴴ X))` via its dual variational
characterization `sup { ‖Tr(Bᴴ X)‖ : ‖B‖_∞ ≤ 1 }`. -/
noncomputable def traceNorm {d : ℕ} (X : Mat d) : ℝ :=
  sSup {r : ℝ | ∃ B : Mat d, opNormMat B ≤ 1 ∧ r = ‖(Bᴴ * X).trace‖}

/-- Induced `1 → 1` trace operator norm `‖Φ‖_{1→1} = sup { ‖Φ(X)‖₁ : ‖X‖₁ ≤ 1 }`
of a superoperator `Φ : Mat d →ₗ[ℂ] Mat d`. -/
noncomputable def opNormTrace {d : ℕ} (Φ : Mat d →ₗ[ℂ] Mat d) : ℝ :=
  sSup {r : ℝ | ∃ X : Mat d, traceNorm X ≤ 1 ∧ r = traceNorm (Φ X)}

/-- Induced `1 → 1` trace operator norm restricted to the real traceless Hermitian
subspace `𝒯₀^{sa}`, i.e. `‖Φ|_{𝒯₀^{sa}}‖_{1→1} = sup { ‖Φ(X)‖₁ : X ∈ 𝒯₀^{sa}, ‖X‖₁ ≤ 1 }`. -/
noncomputable def opNormTraceSa {d : ℕ} (Φ : Mat d →ₗ[ℂ] Mat d) : ℝ :=
  sSup {r : ℝ | ∃ X : Mat d, X.trace = 0 ∧ X.IsHermitian ∧ traceNorm X ≤ 1 ∧ r = traceNorm (Φ X)}

/-- A finite-dimensional quantum density matrix on `ℂ^d`: positive semidefinite
(which in Mathlib bundles `Matrix.IsHermitian`) and unit trace. -/
def IsDensityMatrix {d : ℕ} (ρ : Mat d) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- Trace-annihilating linear superoperator (`Tr ∘ Φ = 0`). -/
def IsTraceAnnihilating {d : ℕ} (Φ : Mat d →ₗ[ℂ] Mat d) : Prop :=
  ∀ X : Mat d, (Φ X).trace = 0

/-- Hermiticity-preserving linear superoperator (`Φ(X)ᴴ = Φ(Xᴴ)`). -/
def IsHermiticityPreserving {d : ℕ} (Φ : Mat d →ₗ[ℂ] Mat d) : Prop :=
  ∀ X : Mat d, (Φ X)ᴴ = Φ Xᴴ

/-- Finite-dimensional GKSL (Lindblad) generator in Schrödinger picture:
`ℒ(X) = -i [H, X] + ∑_k (L_k X L_kᴴ - (1/2) {L_kᴴ L_k, X})`. -/
def gkslGenerator {d m : ℕ} (H : Mat d) (L : Fin m → Mat d) : Mat d →ₗ[ℂ] Mat d where
  toFun X :=
    (-Complex.I) • (H * X - X * H) +
    ∑ k : Fin m,
      (L k * X * (L k)ᴴ - (1 / 2 : ℂ) • ((L k)ᴴ * L k * X + X * (L k)ᴴ * L k))
  map_add' X Y := by
    dsimp only
    have h1 :
        (-Complex.I) • (H * (X + Y) - (X + Y) * H) =
        (-Complex.I) • (H * X - X * H) + (-Complex.I) • (H * Y - Y * H) := by
      simp only [mul_add, add_mul, smul_sub, smul_add]
      abel
    have h2 :
        (∑ k : Fin m,
          (L k * (X + Y) * (L k)ᴴ - (1 / 2 : ℂ) • ((L k)ᴴ * L k * (X + Y) + (X + Y) * (L k)ᴴ * L k))) =
        (∑ k : Fin m,
          (L k * X * (L k)ᴴ - (1 / 2 : ℂ) • ((L k)ᴴ * L k * X + X * (L k)ᴴ * L k))) +
        (∑ k : Fin m,
          (L k * Y * (L k)ᴴ - (1 / 2 : ℂ) • ((L k)ᴴ * L k * Y + Y * (L k)ᴴ * L k))) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      simp only [mul_add, add_mul, smul_add]
      abel
    rw [h1, h2]
    abel
  map_smul' c X := by
    simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul, smul_sub, smul_add,
      smul_comm c, Finset.smul_sum]

/-- Predicate characterizing genuine physical GKSL Lindbladians: admits a Hermitian
Hamiltonian `H` and finitely many jump operators `L : Fin m → Mat d`. -/
def IsGKSL {d : ℕ} (Φ : Mat d →ₗ[ℂ] Mat d) : Prop :=
  ∃ (m : ℕ) (H : Mat d) (L : Fin m → Mat d),
    H.IsHermitian ∧ Φ = gkslGenerator H L

/-- Depolarizing GKSL generator `ℰ_σ(X) = (1/2)(Tr(X) σ - X)` indexed by a matrix `σ`. -/
def depolarizingGKSL {d : ℕ} (σ : Mat d) : Mat d →ₗ[ℂ] Mat d where
  toFun X := (1 / 2 : ℂ) • (X.trace • σ - X)
  map_add' X Y := by
    simp only [Matrix.trace_add, add_smul, smul_sub, smul_add]
    abel
  map_smul' c X := by
    simp only [RingHom.id_apply, Matrix.trace_smul, smul_eq_mul, mul_smul, smul_sub, smul_comm c]

/-- Complex subspace `𝒯₀ = { X ∈ Mat d : Tr(X) = 0 }` of traceless matrices. -/
def tracelessSubspace (d : ℕ) : Submodule ℂ (Mat d) where
  carrier := {X : Mat d | X.trace = 0}
  add_mem' {X Y} hX hY := by
    change (X + Y).trace = 0
    rw [Matrix.trace_add, hX, hY, add_zero]
  zero_mem' := by simp [Matrix.trace_zero]
  smul_mem' c {X} hX := by
    change (c • X).trace = 0
    rw [Matrix.trace_smul, hX, smul_zero]

/-- Real subspace `𝒯₀^{sa} = { X ∈ Mat d : Tr(X) = 0 ∧ Xᴴ = X }` of traceless Hermitian matrices. -/
def tracelessHermitian (d : ℕ) : Submodule ℝ (Mat d) where
  carrier := {X : Mat d | X.trace = 0 ∧ X.IsHermitian}
  add_mem' {X Y} hX hY := ⟨by
    change (X + Y).trace = 0
    rw [Matrix.trace_add, hX.1, hY.1, add_zero], hX.2.add hY.2⟩
  zero_mem' := ⟨by simp [Matrix.trace_zero], Matrix.isHermitian_zero⟩
  smul_mem' c {X} hX := by
    refine ⟨?_, ?_⟩
    · change ((c : ℂ) • X).trace = 0
      rw [Matrix.trace_smul, hX.1, smul_zero]
    · change ((c : ℂ) • X)ᴴ = (c : ℂ) • X
      simp [Matrix.conjTranspose_smul, hX.2.eq]

/-- Every GKSL generator is trace-annihilating. -/
theorem gkslGenerator_trace_zero {d m : ℕ} (H : Mat d) (L : Fin m → Mat d) :
    IsTraceAnnihilating (gkslGenerator H L) := by
  intro X
  simp only [gkslGenerator, LinearMap.coe_mk, AddHom.coe_mk, Matrix.trace_add, Matrix.trace_smul,
    Matrix.trace_sub, Matrix.trace_sum, smul_eq_mul]
  have hH : (H * X).trace - (X * H).trace = 0 := by
    rw [Matrix.trace_mul_comm H X, sub_self]
  have hL : ∀ k : Fin m,
      (L k * X * (L k)ᴴ).trace -
        (1 / 2 : ℂ) * (((L k)ᴴ * L k * X).trace + (X * (L k)ᴴ * L k).trace) = 0 := by
    intro k
    have h1 : (L k * X * (L k)ᴴ).trace = ((L k)ᴴ * L k * X).trace := by
      rw [Matrix.trace_mul_comm (L k * X) (L k)ᴴ, Matrix.mul_assoc]
    have h2 : (X * (L k)ᴴ * L k).trace = ((L k)ᴴ * L k * X).trace := by
      rw [Matrix.mul_assoc X (L k)ᴴ (L k), Matrix.trace_mul_comm X ((L k)ᴴ * L k)]
    rw [h1, h2]
    ring
  rw [hH, mul_zero, zero_add]
  simp only [hL, Finset.sum_const_zero]

/-- A finite-dimensional primitive (unique-steady-state, `0 ∉ σ(ℒ|_{𝒯₀})`) GKSL Lindbladian
with stationary density matrix `ρ_s`. -/
structure PrimitiveLindbladian (d : ℕ) where
  L : Mat d →ₗ[ℂ] Mat d
  ρ_s : Mat d
  isGKSL : IsGKSL L
  isDensity : IsDensityMatrix ρ_s
  stationary : L ρ_s = 0
  ker_traceless : ∀ X : Mat d, X.trace = 0 → L X = 0 → X = 0

/-- Every `PrimitiveLindbladian` is trace-annihilating. -/
theorem PrimitiveLindbladian.trace_zero {d : ℕ} (PL : PrimitiveLindbladian d) :
    IsTraceAnnihilating PL.L := by
  rcases PL.isGKSL with ⟨m, H, L, _, hEq⟩
  rw [hEq]
  exact gkslGenerator_trace_zero H L

/-- Restriction of a trace-annihilating superoperator `Φ` to the invariant traceless
subspace `𝒯₀`. -/
def restrictTraceless {d : ℕ} (Φ : Mat d →ₗ[ℂ] Mat d) (hΦ : IsTraceAnnihilating Φ) :
    tracelessSubspace d →ₗ[ℂ] tracelessSubspace d where
  toFun X := ⟨Φ X.1, hΦ X.1⟩
  map_add' X Y := Subtype.ext (Φ.map_add X.1 Y.1)
  map_smul' c X := Subtype.ext (Φ.map_smul c X.1)

/-- The invertible restriction `A_s := ℒ_s|_{𝒯₀} : 𝒯₀ ≃ₗ[ℂ] 𝒯₀`. -/
noncomputable def PrimitiveLindbladian.restricted {d : ℕ} (PL : PrimitiveLindbladian d) :
    tracelessSubspace d ≃ₗ[ℂ] tracelessSubspace d :=
  LinearEquiv.ofInjectiveEndo (restrictTraceless PL.L PL.trace_zero) <| by
    intro X Y hXY
    apply Subtype.ext
    have hsub : PL.L (X.1 - Y.1) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact congrArg Subtype.val hXY
    have htr : (X.1 - Y.1).trace = 0 := by
      rw [Matrix.trace_sub, X.2, Y.2, sub_self]
    exact sub_eq_zero.mp (PL.ker_traceless (X.1 - Y.1) htr hsub)

/-- The Drazin (group) inverse `ℒ_s♯` on `Mat d`, uniquely defined by
`ℒ_s♯(X) = A_s⁻¹(X - Tr(X) ρ_s)`. -/
noncomputable def PrimitiveLindbladian.drazinMap {d : ℕ} (PL : PrimitiveLindbladian d) :
    Mat d →ₗ[ℂ] Mat d where
  toFun X :=
    (PL.restricted.symm ⟨X - X.trace • PL.ρ_s, by
      change (X - X.trace • PL.ρ_s).trace = 0
      simp [Matrix.trace_sub, Matrix.trace_smul, PL.isDensity.2]⟩).1
  map_add' X Y := by
    dsimp only
    have h :
        (⟨(X + Y) - (X + Y).trace • PL.ρ_s, by
          change ((X + Y) - (X + Y).trace • PL.ρ_s).trace = 0
          simp [Matrix.trace_sub, Matrix.trace_smul, PL.isDensity.2]⟩ : tracelessSubspace d) =
        ⟨X - X.trace • PL.ρ_s, by
          change (X - X.trace • PL.ρ_s).trace = 0
          simp [Matrix.trace_sub, Matrix.trace_smul, PL.isDensity.2]⟩ +
        ⟨Y - Y.trace • PL.ρ_s, by
          change (Y - Y.trace • PL.ρ_s).trace = 0
          simp [Matrix.trace_sub, Matrix.trace_smul, PL.isDensity.2]⟩ := by
      apply Subtype.ext
      simp only [Submodule.coe_add, Matrix.trace_add, add_smul]
      abel
    rw [h, map_add, Submodule.coe_add]
  map_smul' c X := by
    dsimp only
    have h :
        (⟨(c • X) - (c • X).trace • PL.ρ_s, by
          change ((c • X) - (c • X).trace • PL.ρ_s).trace = 0
          simp [Matrix.trace_sub, Matrix.trace_smul, PL.isDensity.2]⟩ : tracelessSubspace d) =
        c • ⟨X - X.trace • PL.ρ_s, by
          change (X - X.trace • PL.ρ_s).trace = 0
          simp [Matrix.trace_sub, Matrix.trace_smul, PL.isDensity.2]⟩ := by
      apply Subtype.ext
      simp only [SetLike.val_smul, Matrix.trace_smul, smul_eq_mul, mul_smul, smul_sub]
    rw [h, map_smul, SetLike.val_smul, RingHom.id_apply]

/-- The image of `drazinMap` lies in `𝒯₀` (`Tr(ℒ_s♯(X)) = 0`). -/
theorem PrimitiveLindbladian.drazinMap_trace_zero {d : ℕ} (PL : PrimitiveLindbladian d) :
    IsTraceAnnihilating PL.drazinMap := fun X =>
  (PL.restricted.symm ⟨X - X.trace • PL.ρ_s, by
    change (X - X.trace • PL.ρ_s).trace = 0
    simp [Matrix.trace_sub, Matrix.trace_smul, PL.isDensity.2]⟩).2

/-- Transport an endomorphism of `𝒯₀` along a linear equivalence `e : 𝒯₀ ≃ₗ[ℂ] V` into
a continuous linear endomorphism of the finite-dimensional normed space `V`. -/
noncomputable def transportEndo {d : ℕ} {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    (e : tracelessSubspace d ≃ₗ[ℂ] V)
    (T : tracelessSubspace d →ₗ[ℂ] tracelessSubspace d) : V →L[ℂ] V :=
  letI : FiniteDimensional ℂ V := Module.Finite.equiv e
  LinearMap.toContinuousLinearMap ((e.toLinearMap.comp T).comp e.symm.toLinearMap)

/-- Transport a linear automorphism of `𝒯₀` along a linear equivalence `e : 𝒯₀ ≃ₗ[ℂ] V` into
a continuous linear automorphism of the finite-dimensional normed space `V`. -/
noncomputable def transportEquiv {d : ℕ} {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    (e : tracelessSubspace d ≃ₗ[ℂ] V)
    (A : tracelessSubspace d ≃ₗ[ℂ] tracelessSubspace d) : V ≃L[ℂ] V :=
  letI : FiniteDimensional ℂ V := Module.Finite.equiv e
  LinearEquiv.toContinuousLinearEquiv ((e.symm.trans A).trans e)

/-- The reduced `ε`-pseudospectrum `Λ_ε(T)` of `T : V →L[𝕜] V`:
`z ∈ Λ_ε(T)` iff either `z • id - T` is not invertible (`z ∈ σ(T)`),
or its inverse `R.symm` has operator norm strictly greater than `ε⁻¹`. -/
def reducedPseudospectrum {𝕜 : Type*} [RCLike 𝕜] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    (T : V →L[𝕜] V) (ε : ℝ) : Set 𝕜 :=
  {z : 𝕜 |
    (¬ ∃ R : V ≃L[𝕜] V, R.toContinuousLinearMap = z • ContinuousLinearMap.id 𝕜 V - T) ∨
    (∃ R : V ≃L[𝕜] V, R.toContinuousLinearMap = z • ContinuousLinearMap.id 𝕜 V - T ∧
      ε⁻¹ < ‖R.symm.toContinuousLinearMap‖)}

/-- **Proposition `prop:ps-stability`, Item 1 (Exact distance to singularity).**
For every finite-dimensional non-trivial normed space `V` over `𝕜 = ℝ` or `ℂ` (`[RCLike 𝕜]`)
and every invertible operator `A : V ≃L[𝕜] V` (in particular `A_s = ℒ_s|_{𝒯₀}` under any norm
`‖·‖_⋆` on `𝒯₀` for `d ≥ 2`, or `ℒ_s|_{𝒯₀^{sa}}` over `ℝ`):
- `0 < ‖A⁻¹‖⁻¹`;
- `{ε > 0 : 0 ∈ Λ_ε(A)}` is `Nonempty` and `BddBelow`, with
  `sInf {ε > 0 : 0 ∈ Λ_ε(A)} = ‖A⁻¹‖⁻¹`;
- `‖A⁻¹‖⁻¹` is the exact attained minimum (`IsLeast`) of
  `{‖Δ‖ : Δ : V →L[𝕜] V, ∃ v ≠ 0, (A + Δ) v = 0}`.
Moreover, for every `2 ≤ d`, both `tracelessSubspace d` and `tracelessHermitian d` are
`Nontrivial`. -/
def Part1_DistanceToSingularity : Prop :=
  (∀ (d : ℕ), 2 ≤ d → Nontrivial (tracelessSubspace d) ∧ Nontrivial (tracelessHermitian d)) ∧
  ∀ (𝕜 : Type) [RCLike 𝕜] (V : Type) [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    [FiniteDimensional 𝕜 V] [Nontrivial V] (A : V ≃L[𝕜] V),
    let S_ps : Set ℝ :=
      {ε : ℝ | 0 < ε ∧ (0 : 𝕜) ∈ reducedPseudospectrum A.toContinuousLinearMap ε}
    let S_sing : Set ℝ :=
      {r : ℝ | ∃ Δ : V →L[𝕜] V, (∃ v : V, v ≠ 0 ∧ (A.toContinuousLinearMap + Δ) v = 0) ∧ ‖Δ‖ = r}
    let ε₀ : ℝ := ‖A.symm.toContinuousLinearMap‖⁻¹
    0 < ε₀ ∧
    S_ps.Nonempty ∧
    BddBelow S_ps ∧
    sInf S_ps = ε₀ ∧
    IsLeast S_sing ε₀

/-- **Proposition `prop:ps-stability`, Item 2 (Non-perturbative stability ball, repaired).**
For any `2 ≤ d`, primitive Lindbladian `PL`, arbitrary norm on `𝒯₀` represented via a normed
space `(V, e : 𝒯₀ ≃ₗ[ℂ] V)`, and any trace-annihilating perturbation `E` satisfying
`‖E|_{𝒯₀}‖_{⋆→⋆} < ε₀⋆`:
- `0 < ε₀⋆` and `‖ℒ_s♯ E|_{𝒯₀}‖_{⋆→⋆} < 1` (both denominators strictly positive);
- There exists a unique trace-1 stationary operator `ρ̃` with `(PL.L + E) ρ̃ = 0`;
- `ρ̃` obeys both Neumann stability inequalities in `eq:ps-neumann-stability`;
- If `E` is Hermiticity-preserving then `ρ̃.IsHermitian`;
- If `PL.L + E` admits a stationary density matrix `σ` (e.g., whenever `PL.L + E` is GKSL),
  then `ρ̃ = σ`, so `ρ̃` is the unique stationary density matrix of `PL.L + E`. -/
def Part2_StabilityBall : Prop :=
  ∀ (d : ℕ) (_hd : 2 ≤ d) (PL : PrimitiveLindbladian d)
    (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V]
    (e : tracelessSubspace d ≃ₗ[ℂ] V)
    (E : Mat d →ₗ[ℂ] Mat d) (hE : IsTraceAnnihilating E),
    let A_V : V ≃L[ℂ] V := transportEquiv e PL.restricted
    let ε₀ : ℝ := ‖A_V.symm.toContinuousLinearMap‖⁻¹
    let E_V : V →L[ℂ] V := transportEndo e (restrictTraceless E hE)
    ‖E_V‖ < ε₀ →
    0 < ε₀ ∧
    ‖A_V.symm.toContinuousLinearMap.comp E_V‖ < 1 ∧
    (∃! ρ_tilde : Mat d, ρ_tilde.trace = 1 ∧ (PL.L + E) ρ_tilde = 0) ∧
    (∀ (ρ_tilde : Mat d) (hρ_tr : ρ_tilde.trace = 1), (PL.L + E) ρ_tilde = 0 →
      let hδ : (ρ_tilde - PL.ρ_s) ∈ tracelessSubspace d := by
        change (ρ_tilde - PL.ρ_s).trace = 0
        simp [Matrix.trace_sub, hρ_tr, PL.isDensity.2]
      let hEρ : E PL.ρ_s ∈ tracelessSubspace d := hE PL.ρ_s
      let hDrazinEρ : PL.drazinMap (E PL.ρ_s) ∈ tracelessSubspace d :=
        PL.drazinMap_trace_zero (E PL.ρ_s)
      ‖e ⟨ρ_tilde - PL.ρ_s, hδ⟩‖ ≤
        ‖e ⟨PL.drazinMap (E PL.ρ_s), hDrazinEρ⟩‖ / (1 - ‖A_V.symm.toContinuousLinearMap.comp E_V‖) ∧
      ‖e ⟨PL.drazinMap (E PL.ρ_s), hDrazinEρ⟩‖ / (1 - ‖A_V.symm.toContinuousLinearMap.comp E_V‖) ≤
        ‖e ⟨E PL.ρ_s, hEρ⟩‖ / (ε₀ - ‖E_V‖) ∧
      (IsHermiticityPreserving E → ρ_tilde.IsHermitian) ∧
      (∀ σ : Mat d, IsDensityMatrix σ → (PL.L + E) σ = 0 → ρ_tilde = σ))

/-- **Proposition `prop:ps-stability`, Item 3 (Exact equivalence with physical GKSL susceptibility).**
For every `2 ≤ d` and primitive Lindbladian `PL`:
1. The traceless-Hermitian trace-norm threshold `ε₀_1sa := (opNormTraceSa PL.drazinMap)⁻¹`
   is strictly positive (`0 < ε₀_1sa`);
2. For every physical GKSL perturbation `E` with `opNormTrace E ≤ 1`, the uniquely determined
   perturbed stationary operator `η ↦ ρ̃_η` on a neighborhood `(-δ, δ)` of `0` is differentiable
   at `η = 0` with exact derivative `-(PL.drazinMap (E PL.ρ_s))` (in the operator-norm Banach
   space `EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)` via `Matrix.toEuclideanCLM`);
3. Every depolarizing generator `depolarizingGKSL σ` (`IsDensityMatrix σ`) is a valid GKSL
   Lindbladian (`IsGKSL`) with `opNormTrace (depolarizingGKSL σ) ≤ 1`;
4. The susceptibility set `S_susc := {‖-(ℒ_s♯ (E ρ_s))‖₁ | IsGKSL E ∧ ‖E‖_{1→1} ≤ 1}` is
   `Nonempty` and `BddAbove`, and satisfies
   `1 / (2 * ε₀_1sa) ≤ sSup S_susc ∧ sSup S_susc ≤ 1 / ε₀_1sa`. -/
def Part3_GKSLSusceptibility : Prop :=
  ∀ (d : ℕ) (_hd : 2 ≤ d) (PL : PrimitiveLindbladian d),
    let ε₀_1sa : ℝ := (opNormTraceSa PL.drazinMap)⁻¹
    let S_susc : Set ℝ :=
      {r : ℝ | ∃ E : Mat d →ₗ[ℂ] Mat d,
        IsGKSL E ∧ opNormTrace E ≤ 1 ∧ r = traceNorm (-(PL.drazinMap (E PL.ρ_s)))}
    0 < ε₀_1sa ∧
    (∀ (E : Mat d →ₗ[ℂ] Mat d), IsGKSL E → opNormTrace E ≤ 1 →
      ∃ (δ : ℝ) (ρ_pert : ℝ → Mat d),
        0 < δ ∧
        ρ_pert 0 = PL.ρ_s ∧
        (∀ η : ℝ, |η| < δ →
          (ρ_pert η).trace = 1 ∧
          (PL.L + (η : ℂ) • E) (ρ_pert η) = 0 ∧
          (∀ X : Mat d, X.trace = 1 → (PL.L + (η : ℂ) • E) X = 0 → X = ρ_pert η)) ∧
        HasDerivAt
          (fun η : ℝ => Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) (ρ_pert η))
          (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) (-(PL.drazinMap (E PL.ρ_s)))) 0) ∧
    (∀ σ : Mat d, IsDensityMatrix σ →
      IsGKSL (depolarizingGKSL σ) ∧ opNormTrace (depolarizingGKSL σ) ≤ 1) ∧
    S_susc.Nonempty ∧
    BddAbove S_susc ∧
    1 / (2 * ε₀_1sa) ≤ sSup S_susc ∧
    sSup S_susc ≤ 1 / ε₀_1sa

/-- Locked target proposition: full conjunction of Items 1, 2, and 3 of Proposition
`prop:ps-stability`. -/
def TargetProp : Prop :=
  Part1_DistanceToSingularity ∧ Part2_StabilityBall ∧ Part3_GKSLSusceptibility

/-- Mandatory non-vacuity witness obligation: exhibits a concrete `d = 2` non-normal thermal
amplitude-damping primitive Lindbladian (`L₀ = (√3/2)|0⟩⟨1|`, `L₁ = (1/2)|1⟩⟨0|`, faithful
steady state `ρ_s = diag(3/4, 1/4) > 0`, non-unital `ℒ(1) ≠ 0`), an explicit normed
coordinate equivalence `e : 𝒯₀ ≃ₗ[ℂ] (Fin 3 → ℂ)`, and a concrete non-trivial physical GKSL
perturbation `E = (1/4) • depolarizingGKSL |0⟩⟨0|` (`IsGKSL E`, `‖E‖_{1→1} ≤ 1`,
`E ρ_s ≠ 0`) lying strictly inside the stability ball (`‖E|_{𝒯₀}‖ < ε₀`). -/
def WitnessProp : Prop :=
  ∃ (PL : PrimitiveLindbladian 2)
    (e : tracelessSubspace 2 ≃ₗ[ℂ] (Fin 3 → ℂ))
    (E : Mat 2 →ₗ[ℂ] Mat 2) (hE : IsTraceAnnihilating E),
    let A_V : (Fin 3 → ℂ) ≃L[ℂ] (Fin 3 → ℂ) := transportEquiv e PL.restricted
    let ε₀ : ℝ := ‖A_V.symm.toContinuousLinearMap‖⁻¹
    let E_V : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ) := transportEndo e (restrictTraceless E hE)
    PL.ρ_s = Matrix.diagonal ![(3 / 4 : ℂ), (1 / 4 : ℂ)] ∧
    PL.ρ_s.PosDef ∧
    PL.L 1 ≠ 0 ∧
    E = (1 / 4 : ℂ) • depolarizingGKSL (Matrix.diagonal ![(1 : ℂ), 0]) ∧
    IsGKSL E ∧
    opNormTrace E ≤ 1 ∧
    E PL.ρ_s ≠ 0 ∧
    ‖E_V‖ < ε₀

end QIMP.PseudospectrumStability

end
