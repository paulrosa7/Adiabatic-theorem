import LeanProofs.ConvexityObstruction.Spec
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Certified Proof: Remark `rem:convexity-obstruction` (Convexity Obstruction for Trace-Ball Local Basins)

Proves `QIMP.ConvexityObstruction.target_theorem : TargetProp` and the non-vacuity witness
`QIMP.ConvexityObstruction.hypotheses_satisfiable : WitnessProp` against the locked
specification in `Spec.lean`.
-/

open scoped ComplexOrder Matrix

namespace QIMP.ConvexityObstruction

/-! ## Section 1: Convexity and Linearity Lemmas for `target_theorem` -/

/-- Scaling a positive semidefinite complex matrix by a nonnegative real scalar preserves
positive semidefiniteness. -/
private lemma posSemidef_ofReal_smul {d : ℕ} {c : ℝ} (hc : 0 ≤ c)
    {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosSemidef) :
    ((c : ℂ) • A).PosSemidef := by
  refine ⟨Matrix.IsHermitian.ext fun i j => ?_, fun x => ?_⟩
  · have hc_star : star (c : ℂ) = (c : ℂ) := by
      simpa only [Complex.star_def] using Complex.conj_ofReal c
    rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
      star_mul, hc_star, hA.isHermitian.apply i j, mul_comm]
  · rw [Matrix.smul_mulVec_assoc, dotProduct_smul, smul_eq_mul]
    obtain ⟨hz_re, hz_im⟩ := Complex.nonneg_iff.mp (hA.2 x)
    refine Complex.nonneg_iff.mpr ⟨?_, ?_⟩
    · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_nonneg hc hz_re
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, ← hz_im, mul_zero,
        zero_mul, add_zero]

/-- Convex combination `(1 - t) ρ + t σ_tilde` of two density matrices for `t ∈ [0, 1]`. -/
private def convexMixture {d : ℕ} (ρ σ_tilde : DensityMatrix d) (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : DensityMatrix d where
  mat := ((1 - t : ℝ) : ℂ) • ρ.mat + (t : ℂ) • σ_tilde.mat
  posSemidef :=
    (posSemidef_ofReal_smul (by linarith) ρ.posSemidef).add
      (posSemidef_ofReal_smul ht0 σ_tilde.posSemidef)
  trace_eq_one := by
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      ρ.trace_eq_one, σ_tilde.trace_eq_one, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      ← Complex.ofReal_add]
    have hsum : (1 - t) + t = (1 : ℝ) := by ring
    rw [hsum, Complex.ofReal_one]

/-- Algebraic displacement of the convex mixture `(1 - t) ρ + t σ_tilde` from `ρ`. -/
private lemma convexMixture_sub_left {d : ℕ} (ρ σ_tilde : Matrix (Fin d) (Fin d) ℂ) (t : ℝ) :
    (((1 - t : ℝ) : ℂ) • ρ + (t : ℂ) • σ_tilde) - ρ = (t : ℂ) • (σ_tilde - ρ) := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.ofReal_sub, Complex.ofReal_one]
  ring

/-- Linearity identity for a linear superoperator `E` fixing `ρ`. -/
private lemma linearMap_convexMixture_sub {d : ℕ}
    (E : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ)
    {ρ σ_tilde : Matrix (Fin d) (Fin d) ℂ} (hEρ : E ρ = ρ) (t : ℝ) :
    E (((1 - t : ℝ) : ℂ) • ρ + (t : ℂ) • σ_tilde) - ρ = (t : ℂ) • (E σ_tilde - ρ) := by
  rw [E.map_add, E.map_smul, E.map_smul, hEρ]
  exact convexMixture_sub_left ρ (E σ_tilde) t

/-! ## Section 2: Main Theorem (`TargetProp`) -/

theorem target_theorem : TargetProp := by
  intro d ρ E dist O η₀ bound hEρ h_hom h_diam hη₀_pos hη₀_lt _hbound_nonneg h_ball σ_tilde
  have ht0 : 0 ≤ η₀ / 2 := by linarith
  have ht1 : η₀ / 2 ≤ 1 := by linarith
  let σ : DensityMatrix d := convexMixture ρ σ_tilde (η₀ / 2) ht0 ht1
  have hσ_mat :
      σ.mat = ((1 - η₀ / 2 : ℝ) : ℂ) • ρ.mat + ((η₀ / 2 : ℝ) : ℂ) • σ_tilde.mat := rfl
  have h_ball_mem : dist (σ.mat - ρ.mat) ≤ η₀ := by
    rw [hσ_mat, convexMixture_sub_left, h_hom (η₀ / 2) (σ_tilde.mat - ρ.mat) ht0]
    have hle : (η₀ / 2) * dist (σ_tilde.mat - ρ.mat) ≤ (η₀ / 2) * 2 :=
      mul_le_mul_of_nonneg_left (h_diam σ_tilde ρ) ht0
    linarith
  have h_lin : E σ.mat - ρ.mat = ((η₀ / 2 : ℝ) : ℂ) • (E σ_tilde.mat - ρ.mat) := by
    rw [hσ_mat]
    exact linearMap_convexMixture_sub E hEρ (η₀ / 2)
  have h_collapse : Complex.abs ((O * (E σ_tilde.mat - ρ.mat)).trace) ≤ (2 / η₀) * bound := by
    have h_applied : Complex.abs ((O * (E σ.mat - ρ.mat)).trace) ≤ bound := h_ball σ h_ball_mem
    rw [h_lin, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      Complex.abs.map_mul, Complex.abs_of_nonneg ht0] at h_applied
    have hpos : 0 < 2 / η₀ := div_pos (by norm_num) hη₀_pos
    have hmul : (2 / η₀) * ((η₀ / 2) * Complex.abs ((O * (E σ_tilde.mat - ρ.mat)).trace)) ≤
        (2 / η₀) * bound :=
      mul_le_mul_of_nonneg_left h_applied hpos.le
    have hcancel : (2 / η₀) * (η₀ / 2) = 1 := by
      rw [← mul_div_assoc, div_mul_cancel₀ (2 : ℝ) hη₀_pos.ne', div_self (by norm_num)]
    calc
      Complex.abs ((O * (E σ_tilde.mat - ρ.mat)).trace)
          = 1 * Complex.abs ((O * (E σ_tilde.mat - ρ.mat)).trace) := (one_mul _).symm
      _ = ((2 / η₀) * (η₀ / 2)) * Complex.abs ((O * (E σ_tilde.mat - ρ.mat)).trace) := by
          rw [hcancel]
      _ = (2 / η₀) * ((η₀ / 2) * Complex.abs ((O * (E σ_tilde.mat - ρ.mat)).trace)) := by
          ring
      _ ≤ (2 / η₀) * bound := hmul
  exact ⟨σ, hσ_mat, h_ball_mem, h_lin, h_collapse⟩

/-! ## Section 3: Non-Vacuity Witness Construction (`WitnessProp`) -/

/-- Every diagonal entry of a positive semidefinite complex matrix is nonnegative in
`ComplexOrder`. -/
private lemma posSemidef_diag_nonneg {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosSemidef) (i : Fin d) : 0 ≤ A i i := by
  let e : Fin d → ℂ := Pi.single i (1 : ℂ)
  have h := hA.2 e
  have hstar : star e = e := by
    ext j
    by_cases hij : j = i
    · subst hij
      simp [e]
    · simp [e, Pi.single_eq_of_ne hij]
  rw [hstar] at h
  dsimp only [e] at h
  rw [Matrix.mulVec_single_one, single_one_dotProduct, Matrix.transpose_apply] at h
  exact h

/-- For any qubit density matrix `σ`, the moduli of its diagonal entries sum to `1`. -/
private lemma qubit_diag_abs_sum (σ : DensityMatrix 2) :
    Complex.abs (σ.mat 0 0) + Complex.abs (σ.mat 1 1) = 1 := by
  have h0 : 0 ≤ σ.mat 0 0 := posSemidef_diag_nonneg σ.posSemidef 0
  have h1 : 0 ≤ σ.mat 1 1 := posSemidef_diag_nonneg σ.posSemidef 1
  have habs0 : (σ.mat 0 0).re = Complex.abs (σ.mat 0 0) := Complex.re_eq_abs.mpr h0
  have habs1 : (σ.mat 1 1).re = Complex.abs (σ.mat 1 1) := Complex.re_eq_abs.mpr h1
  have htr : σ.mat 0 0 + σ.mat 1 1 = 1 := by
    have h := σ.trace_eq_one
    rw [Matrix.trace, Fin.sum_univ_two] at h
    simpa only [Matrix.diag_apply] using h
  have hre := congrArg Complex.re htr
  simp only [Complex.add_re, Complex.one_re] at hre
  linarith

/-- Maximally mixed qubit stationary state `ρ = (1/2) I₂`. -/
private noncomputable def witnessRho : DensityMatrix 2 where
  mat := ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  posSemidef := posSemidef_ofReal_smul (by norm_num) Matrix.PosSemidef.one
  trace_eq_one := by
    rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, Nat.cast_ofNat]
    norm_num

/-- Pure computational-basis qubit state `σ_tilde = |0⟩⟨0| = diag(1, 0)`. -/
private def witnessSigmaTilde : DensityMatrix 2 where
  mat := Matrix.diagonal ![(1 : ℂ), 0]
  posSemidef := Matrix.posSemidef_diagonal_iff.mpr <| Fin.forall_fin_two.mpr
    ⟨by simp [Complex.nonneg_iff], by simp⟩
  trace_eq_one := by
    rw [Matrix.trace_diagonal, Fin.sum_univ_two]
    simp

/-- Non-identity qubit depolarizing channel `E(X) = (1/2) (Tr(X) ρ + X)` fixing `ρ`. -/
private noncomputable def witnessE :
    Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun X := ((1 / 2 : ℝ) : ℂ) • (X.trace • witnessRho.mat + X)
  map_add' X Y := by
    dsimp only
    rw [Matrix.trace_add]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  map_smul' c X := by
    dsimp only
    rw [Matrix.trace_smul, smul_eq_mul, RingHom.id_apply]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring

/-- Diagonal `ℓ₁` seminorm on `2 × 2` matrices: `dist(X) = |X_{00}| + |X_{11}|`. -/
private noncomputable def witnessDist (X : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  Complex.abs (X 0 0) + Complex.abs (X 1 1)

/-- Pauli-Z observable `O = diag(1, -1)`. -/
private def witnessO : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![(1 : ℂ), -1]

/-- Action of the depolarizing channel `witnessE` on any qubit density matrix `σ`:
`E(σ) - ρ = (1/2) (σ - ρ)`. -/
private lemma witnessE_sub_rho (σ : DensityMatrix 2) :
    witnessE σ.mat - witnessRho.mat = ((1 / 2 : ℝ) : ℂ) • (σ.mat - witnessRho.mat) := by
  change ((1 / 2 : ℝ) : ℂ) • (σ.mat.trace • witnessRho.mat + σ.mat) - witnessRho.mat =
    ((1 / 2 : ℝ) : ℂ) • (σ.mat - witnessRho.mat)
  rw [σ.trace_eq_one, one_smul]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  ring

/-- Trace formula for the Pauli-Z observable `O = diag(1, -1)`. -/
private lemma trace_witnessO_mul (X : Matrix (Fin 2) (Fin 2) ℂ) :
    (witnessO * X).trace = X 0 0 - X 1 1 := by
  rw [witnessO, Matrix.trace, Fin.sum_univ_two]
  simp only [Matrix.diag_apply, Matrix.diagonal_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons]
  ring

private lemma witness_diff_00 :
    (witnessSigmaTilde.mat - witnessRho.mat) 0 0 = ((1 / 2 : ℝ) : ℂ) := by
  simp only [witnessSigmaTilde, witnessRho, Matrix.sub_apply, Matrix.diagonal_apply_eq,
    Matrix.cons_val_zero, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  norm_num

private lemma witness_diff_11 :
    (witnessSigmaTilde.mat - witnessRho.mat) 1 1 = ((-1 / 2 : ℝ) : ℂ) := by
  simp only [witnessSigmaTilde, witnessRho, Matrix.sub_apply, Matrix.diagonal_apply_eq,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_one,
    Complex.ofReal_ofNat]
  norm_num

theorem hypotheses_satisfiable : WitnessProp := by
  refine ⟨witnessRho, witnessSigmaTilde, witnessE, witnessDist, witnessO, (1 / 2 : ℝ), (1 / 4 : ℝ),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · intro h
    have h00 : (witnessRho.mat 0 0).re = (witnessSigmaTilde.mat 0 0).re :=
      congrArg Complex.re (congrFun (congrFun (congrArg DensityMatrix.mat h) 0) 0)
    simp only [witnessRho, witnessSigmaTilde, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one, Complex.ofReal_re, Matrix.diagonal_apply_eq,
      Matrix.cons_val_zero, Complex.one_re] at h00
    norm_num at h00
  · intro X
    rfl
  · exact sub_eq_zero.mp (by rw [witnessE_sub_rho witnessRho, sub_self, smul_zero])
  · intro h
    have hsub : witnessE witnessSigmaTilde.mat - witnessRho.mat =
        witnessSigmaTilde.mat - witnessRho.mat := by rw [h]
    rw [witnessE_sub_rho witnessSigmaTilde] at hsub
    have h00 : (((1 / 2 : ℝ) : ℂ) • (witnessSigmaTilde.mat - witnessRho.mat)) 0 0 =
        (witnessSigmaTilde.mat - witnessRho.mat) 0 0 :=
      congrFun (congrFun hsub 0) 0
    rw [Matrix.smul_apply, smul_eq_mul, witness_diff_00] at h00
    have hre := congrArg Complex.re h00
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
    norm_num at hre
  · rfl
  · intro h
    have h00 : witnessO 0 0 = (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 :=
      congrFun (congrFun h 0) 0
    simp only [witnessO, Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Matrix.zero_apply] at h00
    exact one_ne_zero h00
  · rfl
  · norm_num
  · norm_num
  · norm_num
  · intro X
    exact add_nonneg (Complex.abs.nonneg _) (Complex.abs.nonneg _)
  · intro X Y
    unfold witnessDist
    simp only [Matrix.add_apply]
    have h0 := Complex.abs.add_le (X 0 0) (Y 0 0)
    have h1 := Complex.abs.add_le (X 1 1) (Y 1 1)
    linarith
  · intro c X hc
    unfold witnessDist
    simp only [Matrix.smul_apply, smul_eq_mul, Complex.abs.map_mul, Complex.abs_of_nonneg hc]
    ring
  · intro σ₁ σ₂
    unfold witnessDist
    simp only [Matrix.sub_apply]
    have h0 := Complex.abs.sub_le_add (σ₁.mat 0 0) (σ₂.mat 0 0)
    have h1 := Complex.abs.sub_le_add (σ₁.mat 1 1) (σ₂.mat 1 1)
    have hs1 := qubit_diag_abs_sum σ₁
    have hs2 := qubit_diag_abs_sum σ₂
    linarith
  · unfold witnessDist
    rw [witness_diff_00, witness_diff_11,
      Complex.abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      Complex.abs_ofReal, abs_of_nonpos (by norm_num : (-1 / 2 : ℝ) ≤ 0)]
    norm_num
  · rw [witnessE_sub_rho witnessSigmaTilde, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      trace_witnessO_mul, witness_diff_00, witness_diff_11]
    have hdiff : ((1 / 2 : ℝ) : ℂ) - ((-1 / 2 : ℝ) : ℂ) = (1 : ℂ) := by
      simp only [Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_ofNat]
      norm_num
    rw [hdiff, mul_one, Complex.abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  · intro σ hσ
    rw [witnessE_sub_rho σ, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      trace_witnessO_mul, Complex.abs.map_mul,
      Complex.abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have htri : Complex.abs ((σ.mat - witnessRho.mat) 0 0 - (σ.mat - witnessRho.mat) 1 1) ≤
        witnessDist (σ.mat - witnessRho.mat) :=
      Complex.abs.sub_le_add _ _
    linarith

end QIMP.ConvexityObstruction
