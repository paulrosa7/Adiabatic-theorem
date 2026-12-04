import LeanProofs.PseudospectrumStability.Spec
import LeanProofs.PseudospectrumStability.Lemmas.Part1
import LeanProofs.PseudospectrumStability.Lemmas.TraceNorm
import LeanProofs.PseudospectrumStability.Lemmas.Part2

/-!
# Non-Vacuity Witness (`WitnessProp`)

Constructs the explicit `d = 2` non-normal thermal amplitude-damping primitive Lindbladian
(`L₀ = (√3/2)|0⟩⟨1|`, `L₁ = (1/2)|1⟩⟨0|`, steady state `ρ_s = diag(3/4, 1/4) > 0`,
non-unital `ℒ(1) ≠ 0`), coordinate equivalence `e : 𝒯₀ ≃ₗ[ℂ] (Fin 3 → ℂ)`, and physical
GKSL perturbation `E = (1/4) • depolarizingGKSL |0⟩⟨0|` strictly inside the stability ball.
-/

open scoped ComplexOrder Matrix

noncomputable section

namespace QIMP.PseudospectrumStability

/-- Jump operators `L₀ = (√3/2)|0⟩⟨1|` and `L₁ = (1/2)|1⟩⟨0|` for the `d = 2` witness. -/
def witnessJumps : Fin 2 → Mat 2
  | ⟨0, _⟩ => ![![0, ((Real.sqrt 3 / 2 : ℝ) : ℂ)], ![0, 0]]
  | ⟨1, _⟩ => ![![0, 0], ![(1 / 2 : ℂ), 0]]

/-- Concrete `d = 2` thermal amplitude-damping GKSL Lindbladian. -/
def witnessL : Mat 2 →ₗ[ℂ] Mat 2 :=
  gkslGenerator 0 witnessJumps

/-- Concrete faithful stationary density matrix `ρ_s = diag(3/4, 1/4)`. -/
def witnessRho : Mat 2 :=
  Matrix.diagonal ![(3 / 4 : ℂ), (1 / 4 : ℂ)]

/-- Explicit entry formulas for `witnessL X`. -/
lemma witnessL_00 (X : Mat 2) :
    (witnessL X) 0 0 = (3 / 4 : ℂ) * X 1 1 - (1 / 4 : ℂ) * X 0 0 := by
  have hsq : ((Real.sqrt 3 / 2 : ℝ) : ℂ) * ((Real.sqrt 3 / 2 : ℝ) : ℂ) = (3 / 4 : ℂ) := by
    rw [← Complex.ofReal_mul]
    have hr : (Real.sqrt 3 / 2 : ℝ) * (Real.sqrt 3 / 2 : ℝ) = 3 / 4 := by
      have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      linarith
    rw [hr]
    norm_num
  simp only [witnessL, gkslGenerator, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.zero_mul, Matrix.mul_zero, sub_self, smul_zero, zero_add,
    Matrix.sum_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, smul_eq_mul,
    witnessJumps, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Complex.star_def, Complex.conj_ofReal, map_zero, map_div₀, map_one, map_ofNat]
  calc _ = (((Real.sqrt 3 / 2 : ℝ) : ℂ) * ((Real.sqrt 3 / 2 : ℝ) : ℂ)) * X 1 1 -
        (1 / 4 : ℂ) * X 0 0 := by ring
    _ = (3 / 4 : ℂ) * X 1 1 - (1 / 4 : ℂ) * X 0 0 := by rw [hsq]

lemma witnessL_01 (X : Mat 2) :
    (witnessL X) 0 1 = -(1 / 2 : ℂ) * X 0 1 := by
  have hsq : ((Real.sqrt 3 / 2 : ℝ) : ℂ) * ((Real.sqrt 3 / 2 : ℝ) : ℂ) = (3 / 4 : ℂ) := by
    rw [← Complex.ofReal_mul]
    have hr : (Real.sqrt 3 / 2 : ℝ) * (Real.sqrt 3 / 2 : ℝ) = 3 / 4 := by
      have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      linarith
    rw [hr]
    norm_num
  simp only [witnessL, gkslGenerator, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.zero_mul, Matrix.mul_zero, sub_self, smul_zero, zero_add,
    Matrix.sum_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, smul_eq_mul,
    witnessJumps, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Complex.star_def, Complex.conj_ofReal, map_zero, map_div₀, map_one, map_ofNat]
  have h1 : (0 : ℂ) - (1 / 2 : ℂ) * (0 + X 0 1 * ((Real.sqrt 3 / 2 : ℝ) : ℂ) *
      ((Real.sqrt 3 / 2 : ℝ) : ℂ)) +
      (0 - (1 / 2 : ℂ) * ((1 / 2 : ℂ) * (1 / 2 : ℂ) * X 0 1 + 0)) =
      -(1 / 2 : ℂ) * (((Real.sqrt 3 / 2 : ℝ) : ℂ) * ((Real.sqrt 3 / 2 : ℝ) : ℂ) + 1 / 4) * X 0 1 := by
    ring
  calc _ = -(1 / 2 : ℂ) * (((Real.sqrt 3 / 2 : ℝ) : ℂ) * ((Real.sqrt 3 / 2 : ℝ) : ℂ) + 1 / 4) * X 0 1 := by
        simpa using h1
    _ = -(1 / 2 : ℂ) * ((3 / 4 : ℂ) + 1 / 4) * X 0 1 := by rw [hsq]
    _ = -(1 / 2 : ℂ) * X 0 1 := by ring

lemma witnessL_10 (X : Mat 2) :
    (witnessL X) 1 0 = -(1 / 2 : ℂ) * X 1 0 := by
  have hsq : ((Real.sqrt 3 / 2 : ℝ) : ℂ) * ((Real.sqrt 3 / 2 : ℝ) : ℂ) = (3 / 4 : ℂ) := by
    rw [← Complex.ofReal_mul]
    have hr : (Real.sqrt 3 / 2 : ℝ) * (Real.sqrt 3 / 2 : ℝ) = 3 / 4 := by
      have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      linarith
    rw [hr]
    norm_num
  simp only [witnessL, gkslGenerator, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.zero_mul, Matrix.mul_zero, sub_self, smul_zero, zero_add,
    Matrix.sum_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, smul_eq_mul,
    witnessJumps, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Complex.star_def, Complex.conj_ofReal, map_zero, map_div₀, map_one, map_ofNat]
  have h1 : (0 : ℂ) - (1 / 2 : ℂ) * (((Real.sqrt 3 / 2 : ℝ) : ℂ) *
      ((Real.sqrt 3 / 2 : ℝ) : ℂ) * X 1 0 + 0) +
      (0 - (1 / 2 : ℂ) * (0 + X 1 0 * (1 / 2 : ℂ) * (1 / 2 : ℂ))) =
      -(1 / 2 : ℂ) * (((Real.sqrt 3 / 2 : ℝ) : ℂ) * ((Real.sqrt 3 / 2 : ℝ) : ℂ) + 1 / 4) * X 1 0 := by
    ring
  calc _ = -(1 / 2 : ℂ) * (((Real.sqrt 3 / 2 : ℝ) : ℂ) * ((Real.sqrt 3 / 2 : ℝ) : ℂ) + 1 / 4) * X 1 0 := by
        simpa using h1
    _ = -(1 / 2 : ℂ) * ((3 / 4 : ℂ) + 1 / 4) * X 1 0 := by rw [hsq]
    _ = -(1 / 2 : ℂ) * X 1 0 := by ring

lemma witnessL_11 (X : Mat 2) :
    (witnessL X) 1 1 = (1 / 4 : ℂ) * X 0 0 - (3 / 4 : ℂ) * X 1 1 := by
  have htr : (witnessL X).trace = 0 := gkslGenerator_trace_zero 0 witnessJumps X
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two] at htr
  rw [witnessL_00] at htr
  linear_combination htr

lemma witnessRho_posDef : witnessRho.PosDef := by
  rw [witnessRho, Matrix.posDef_diagonal_iff]
  intro i
  fin_cases i
  · change (0 : ℂ) < (3 / 4 : ℂ)
    rw [Complex.lt_def]
    constructor <;> norm_num
  · change (0 : ℂ) < (1 / 4 : ℂ)
    rw [Complex.lt_def]
    constructor <;> norm_num

lemma witnessRho_isDensity : IsDensityMatrix witnessRho := by
  refine ⟨witnessRho_posDef.posSemidef, ?_⟩
  simp only [witnessRho, Matrix.trace_diagonal, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  norm_num

lemma witnessL_stationary : witnessL witnessRho = 0 := by
  ext i j
  fin_cases i <;> fin_cases j
  · simp [witnessL_00, witnessRho]; ring
  · simp [witnessL_01, witnessRho]
  · simp [witnessL_10, witnessRho]
  · simp [witnessL_11, witnessRho]; ring

lemma witnessL_ker_traceless : ∀ X : Mat 2, X.trace = 0 → witnessL X = 0 → X = 0 := by
  intro X htr hLX
  have htr' : X 0 0 + X 1 1 = 0 := by
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using htr
  have h00 : (3 / 4 : ℂ) * X 1 1 - (1 / 4 : ℂ) * X 0 0 = 0 := by
    rw [← witnessL_00 X, hLX]; rfl
  have h01 : -(1 / 2 : ℂ) * X 0 1 = 0 := by
    rw [← witnessL_01 X, hLX]; rfl
  have h10 : -(1 / 2 : ℂ) * X 1 0 = 0 := by
    rw [← witnessL_10 X, hLX]; rfl
  ext i j
  fin_cases i <;> fin_cases j
  · change X 0 0 = 0; linear_combination (3 / 4 : ℂ) * htr' - h00
  · change X 0 1 = 0; linear_combination -2 * h01
  · change X 1 0 = 0; linear_combination -2 * h10
  · change X 1 1 = 0; linear_combination (1 / 4 : ℂ) * htr' + h00

/-- Concrete `PrimitiveLindbladian 2` witness. -/
def witnessPL : PrimitiveLindbladian 2 where
  L := witnessL
  ρ_s := witnessRho
  isGKSL := ⟨2, 0, witnessJumps, Matrix.isHermitian_zero, rfl⟩
  isDensity := witnessRho_isDensity
  stationary := witnessL_stationary
  ker_traceless := witnessL_ker_traceless

/-- Explicit coordinate equivalence `e : 𝒯₀(ℂ²) ≃ₗ[ℂ] (Fin 3 → ℂ)`. -/
def witnessEquiv : tracelessSubspace 2 ≃ₗ[ℂ] (Fin 3 → ℂ) where
  toFun X := ![X.1 0 0, X.1 0 1, X.1 1 0]
  map_add' X Y := by
    ext i; fin_cases i <;> simp
  map_smul' c X := by
    ext i; fin_cases i <;> simp
  invFun v := ⟨Matrix.of ![![v 0, v 1], ![v 2, -v 0]], by
    change Matrix.trace (Matrix.of ![![v 0, v 1], ![v 2, -v 0]]) = 0
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]⟩
  left_inv X := by
    apply Subtype.ext
    have htr0 : X.1.trace = 0 := X.2
    have htr : X.1 0 0 + X.1 1 1 = 0 := by
      simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using htr0
    ext i j
    fin_cases i <;> fin_cases j
    · rfl
    · rfl
    · rfl
    · change -X.1 0 0 = X.1 1 1
      linear_combination -htr
  right_inv v := by
    ext i
    fin_cases i <;> rfl

/-- Pure state `|0⟩⟨0| = diag(1, 0)`. -/
def ketZeroState : Mat 2 :=
  Matrix.diagonal ![(1 : ℂ), 0]

lemma ketZeroState_isDensity : IsDensityMatrix ketZeroState := by
  refine ⟨?_, ?_⟩
  · rw [ketZeroState, Matrix.posSemidef_diagonal_iff]
    intro i
    fin_cases i
    · change (0 : ℂ) ≤ 1; rw [Complex.le_def]; constructor <;> norm_num
    · change (0 : ℂ) ≤ 0; exact le_rfl
  · simp [ketZeroState, Matrix.trace_diagonal, Fin.sum_univ_two]

/-- **Non-vacuity theorem (`WitnessProp`)**. -/
theorem witness_satisfiable : WitnessProp := by
  set E : Mat 2 →ₗ[ℂ] Mat 2 := (1 / 4 : ℂ) • depolarizingGKSL ketZeroState
  have hE_gksl : IsGKSL E := by
    have h1 : IsGKSL (depolarizingGKSL ketZeroState) :=
      depolarizingGKSL_isGKSL ketZeroState_isDensity
    simpa [E] using IsGKSL.smul_nonneg (c := (1 / 4 : ℝ)) (by norm_num) h1
  have hE_tr : IsTraceAnnihilating E := hE_gksl.isTraceAnnihilating
  refine ⟨witnessPL, witnessEquiv, E, hE_tr, ?_⟩
  dsimp only
  set A_V : (Fin 3 → ℂ) ≃L[ℂ] (Fin 3 → ℂ) := transportEquiv witnessEquiv witnessPL.restricted
  set ε₀ : ℝ := ‖A_V.symm.toContinuousLinearMap‖⁻¹
  set E_V : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ) :=
    transportEndo witnessEquiv (restrictTraceless E hE_tr)
  -- Explicit formula for A_V
  have hA_V_apply : ∀ v : Fin 3 → ℂ,
      A_V v = ![-v 0, -(1 / 2 : ℂ) * v 1, -(1 / 2 : ℂ) * v 2] := by
    intro v
    have h1 : A_V v = witnessEquiv (witnessPL.restricted (witnessEquiv.symm v)) := by
      simp [A_V, transportEquiv]
    rw [h1]
    ext i
    fin_cases i
    · change (witnessL ![![v 0, v 1], ![v 2, -v 0]]) 0 0 = -v 0
      rw [witnessL_00]; simp; ring
    · change (witnessL ![![v 0, v 1], ![v 2, -v 0]]) 0 1 = -(1 / 2 : ℂ) * v 1
      rw [witnessL_01]; simp
    · change (witnessL ![![v 0, v 1], ![v 2, -v 0]]) 1 0 = -(1 / 2 : ℂ) * v 2
      rw [witnessL_10]; simp
  -- Explicit formula for A_V.symm
  have hA_V_symm_apply : ∀ v : Fin 3 → ℂ,
      A_V.symm v = ![-v 0, -2 * v 1, -2 * v 2] := by
    intro v
    apply A_V.injective
    rw [ContinuousLinearEquiv.apply_symm_apply, hA_V_apply]
    ext i
    fin_cases i <;> simp
  -- Bound ‖A_V.symm‖ ≤ 2, hence 1 / 2 ≤ ε₀
  have hA_V_symm_le : ‖A_V.symm.toContinuousLinearMap‖ ≤ 2 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro v
    change ‖A_V.symm v‖ ≤ 2 * ‖v‖
    rw [hA_V_symm_apply, pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    fin_cases i
    · change ‖-v 0‖ ≤ 2 * ‖v‖
      rw [norm_neg]
      have h0 : ‖v 0‖ ≤ ‖v‖ := norm_le_pi_norm v 0
      linarith [norm_nonneg v]
    · change ‖-2 * v 1‖ ≤ 2 * ‖v‖
      rw [norm_mul, norm_neg, Complex.norm_ofNat]
      have h1 : ‖v 1‖ ≤ ‖v‖ := norm_le_pi_norm v 1
      linarith
    · change ‖-2 * v 2‖ ≤ 2 * ‖v‖
      rw [norm_mul, norm_neg, Complex.norm_ofNat]
      have h2 : ‖v 2‖ ≤ ‖v‖ := norm_le_pi_norm v 2
      linarith
  have hAsymm_pos : 0 < ‖A_V.symm.toContinuousLinearMap‖ := norm_symm_pos A_V
  have hε₀_ge : (1 / 2 : ℝ) ≤ ε₀ := by
    rw [one_div]
    exact inv_anti₀ hAsymm_pos hA_V_symm_le
  -- Explicit formula for E_V: E_V v = -(1/8) • v
  have hE_V_apply : ∀ v : Fin 3 → ℂ, E_V v = (-(1 / 8 : ℂ)) • v := by
    intro v
    have h1 : E_V v = witnessEquiv (restrictTraceless E hE_tr (witnessEquiv.symm v)) := by
      simp [E_V, transportEndo]
    rw [h1]
    have htr0 : (witnessEquiv.symm v).1.trace = 0 := (witnessEquiv.symm v).2
    ext i
    fin_cases i
    · change (1 / 4 : ℂ) * ((1 / 2 : ℂ) * ((witnessEquiv.symm v).1.trace * ketZeroState 0 0 -
        (witnessEquiv.symm v).1 0 0)) = -(1 / 8 : ℂ) * v 0
      rw [htr0]; simp [witnessEquiv]; ring
    · change (1 / 4 : ℂ) * ((1 / 2 : ℂ) * ((witnessEquiv.symm v).1.trace * ketZeroState 0 1 -
        (witnessEquiv.symm v).1 0 1)) = -(1 / 8 : ℂ) * v 1
      rw [htr0]; simp [witnessEquiv]; ring
    · change (1 / 4 : ℂ) * ((1 / 2 : ℂ) * ((witnessEquiv.symm v).1.trace * ketZeroState 1 0 -
        (witnessEquiv.symm v).1 1 0)) = -(1 / 8 : ℂ) * v 2
      rw [htr0]; simp [witnessEquiv]; ring
  have hE_V_le : ‖E_V‖ ≤ 1 / 8 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro v
    rw [hE_V_apply, norm_smul]
    have h18 : ‖-(1 / 8 : ℂ)‖ = 1 / 8 := by norm_num
    rw [h18]
  -- Assemble all 8 conjuncts of WitnessProp
  refine ⟨rfl, witnessRho_posDef, ?_, rfl, hE_gksl, ?_, ?_, ?_⟩
  · -- witnessPL.L 1 ≠ 0
    intro h
    have h00 := congr_fun (congr_fun h 0) 0
    change (witnessL 1) 0 0 = 0 at h00
    rw [witnessL_00] at h00
    norm_num at h00
  · -- opNormTrace E ≤ 1
    rw [show E = (1 / 4 : ℂ) • depolarizingGKSL ketZeroState from rfl, opNormTrace_smul]
    have h14 : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
    have hdep : opNormTrace (depolarizingGKSL ketZeroState) ≤ 1 :=
      depolarizingGKSL_opNormTrace_le_one ketZeroState_isDensity
    rw [h14]
    linarith
  · -- E witnessPL.ρ_s ≠ 0
    intro h
    have h00 := congr_fun (congr_fun h 0) 0
    change ((1 / 4 : ℂ) • depolarizingGKSL ketZeroState witnessRho) 0 0 = 0 at h00
    simp only [depolarizingGKSL, LinearMap.coe_mk, AddHom.coe_mk, witnessRho_isDensity.2,
      one_smul, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul] at h00
    simp only [ketZeroState, witnessRho, Matrix.diagonal_apply_eq, Matrix.cons_val_zero] at h00
    norm_num at h00
  · -- ‖E_V‖ < ε₀
    linarith

end QIMP.PseudospectrumStability

end
