import LeanProofs.PseudospectrumStability.Spec
import Mathlib.LinearAlgebra.Matrix.Spectrum
import Mathlib.Data.Fintype.BigOperators

/-!
# Trace Norm, Operator Norm, Spectral Formula, Jordan Decomposition, and Depolarizing GKSL

Provides all foundational matrix-analysis lemmas for `opNormMat`, `traceNorm`,
`opNormTrace`, `opNormTraceSa`, `IsGKSL`, and `depolarizingGKSL`.
-/

open scoped ComplexOrder Matrix

noncomputable section

namespace QIMP.PseudospectrumStability

/-! ## Section 1: Properties of `opNormMat` -/

lemma opNormMat_nonneg {d : ℕ} (A : Mat d) : 0 ≤ opNormMat A :=
  norm_nonneg _

lemma opNormMat_zero {d : ℕ} : opNormMat (0 : Mat d) = 0 := by
  simp [opNormMat]

lemma opNormMat_one_le {d : ℕ} : opNormMat (1 : Mat d) ≤ 1 := by
  simp only [opNormMat, map_one]
  exact ContinuousLinearMap.norm_id_le

lemma opNormMat_conjTranspose {d : ℕ} (A : Mat d) : opNormMat Aᴴ = opNormMat A := by
  simp only [opNormMat]
  have h : Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) Aᴴ =
      ContinuousLinearMap.adjoint (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) A) :=
    map_star (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)) A
  rw [h]
  exact ContinuousLinearMap.adjoint.norm_map _

lemma opNormMat_mul_le {d : ℕ} (A B : Mat d) :
    opNormMat (A * B) ≤ opNormMat A * opNormMat B := by
  simp only [opNormMat, map_mul]
  exact ContinuousLinearMap.opNorm_comp_le _ _

lemma opNormMat_unitary_le {d : ℕ} {U : Mat d} (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    opNormMat U ≤ 1 := by
  have hmul : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  set T : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d) :=
    Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) U
  have hstar : star T * T = 1 := by
    change star (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) U) *
      Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) U = 1
    rw [← map_star, ← map_mul]
    change Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) (Uᴴ * U) = 1
    rw [hmul, map_one]
  have hsq : opNormMat U * opNormMat U ≤ 1 := by
    calc opNormMat U * opNormMat U
        = ‖T‖ * ‖T‖ := rfl
      _ = ‖star T * T‖ := (CStarRing.norm_star_mul_self (x := T)).symm
      _ = ‖(1 : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d))‖ := by rw [hstar]
      _ ≤ 1 := ContinuousLinearMap.norm_id_le
  nlinarith [opNormMat_nonneg U]

lemma euclidean_norm_apply_le {d : ℕ} (x : EuclideanSpace ℂ (Fin d)) (i : Fin d) :
    ‖x i‖ ≤ ‖x‖ := by
  rw [EuclideanSpace.norm_eq]
  apply Real.le_sqrt_of_sq_le
  exact Finset.single_le_sum (fun j _ => sq_nonneg ‖x j‖) (Finset.mem_univ i)

lemma norm_entry_le_opNormMat {d : ℕ} (A : Mat d) (i j : Fin d) :
    ‖A i j‖ ≤ opNormMat A := by
  set ej : EuclideanSpace ℂ (Fin d) := EuclideanSpace.single j (1 : ℂ)
  have hej_norm : ‖ej‖ = 1 := by
    simp [ej, EuclideanSpace.norm_single]
  have hentry : (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) A ej) i = A i j := by
    have h := Matrix.piLp_equiv_toEuclideanCLM (n := Fin d) (𝕜 := ℂ) A ej
    have hval := congr_fun h i
    simpa [ej, Matrix.toLin'_apply, Matrix.mulVec_single_one] using hval
  calc ‖A i j‖
      = ‖(Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) A ej) i‖ := by rw [hentry]
    _ ≤ ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) A ej‖ := euclidean_norm_apply_le _ i
    _ ≤ opNormMat A * ‖ej‖ := (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) A).le_opNorm ej
    _ = opNormMat A := by rw [hej_norm, mul_one]

lemma opNormMat_diagonal_le {d : ℕ} (f : Fin d → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ i, ‖f i‖ ≤ M) : opNormMat (Matrix.diagonal f) ≤ M := by
  apply ContinuousLinearMap.opNorm_le_bound _ hM
  intro x
  have hsq : ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) (Matrix.diagonal f) x‖ ^ 2 ≤
      (M * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hi : (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) (Matrix.diagonal f) x) i = f i * x i := by
      have h := Matrix.piLp_equiv_toEuclideanCLM (n := Fin d) (𝕜 := ℂ) (Matrix.diagonal f) x
      have hval := congr_fun h i
      simpa [Matrix.toLin'_apply, Matrix.mulVec_diagonal] using hval
    rw [hi, norm_mul, mul_pow]
    gcongr
    exact hf i
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) (Matrix.diagonal f) x),
    mul_nonneg hM (norm_nonneg x)]

/-- Elementary matrix unit `E_{ij}` with `1` at `(i, j)` and `0` elsewhere. -/
def elemMat {d : ℕ} (i j : Fin d) : Mat d :=
  Matrix.of fun a b => if a = i ∧ b = j then (1 : ℂ) else 0

lemma opNormMat_elemMat_le {d : ℕ} (i j : Fin d) :
    opNormMat (elemMat i j) ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  have happly : ∀ k : Fin d,
      (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) (elemMat i j) x) k =
        if k = i then x j else 0 := by
    intro k
    have h := Matrix.piLp_equiv_toEuclideanCLM (n := Fin d) (𝕜 := ℂ) (elemMat i j) x
    have hval := congr_fun h k
    change (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) (elemMat i j) x) k =
      ∑ b : Fin d, (elemMat i j k b) * x b at hval
    rw [hval]
    simp only [elemMat, Matrix.of_apply]
    by_cases hki : k = i
    · subst hki
      simp
    · simp [hki]
  have hnorm_eq : ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) (elemMat i j) x‖ = ‖x j‖ := by
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ k : Fin d,
        ‖(Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) (elemMat i j) x) k‖ ^ 2 =
        ‖x j‖ ^ 2 := by
      simp_rw [happly]
      have hite : ∀ k : Fin d, ‖if k = i then x j else 0‖ ^ 2 = if k = i then ‖x j‖ ^ 2 else 0 := by
        intro k; split_ifs <;> simp
      simp_rw [hite]
      simp
    rw [hsum, Real.sqrt_sq (norm_nonneg _)]
  rw [hnorm_eq]
  exact euclidean_norm_apply_le x j

/-! ## Section 2: Basic Properties of `traceNorm` -/

lemma norm_trace_conjTranspose_mul_le {d : ℕ} {B X : Mat d} (hB : opNormMat B ≤ 1) :
    ‖(Bᴴ * X).trace‖ ≤ ∑ i : Fin d, ∑ j : Fin d, ‖X j i‖ := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  calc ‖∑ i : Fin d, ∑ j : Fin d, star (B j i) * X j i‖
      ≤ ∑ i : Fin d, ‖∑ j : Fin d, star (B j i) * X j i‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin d, ∑ j : Fin d, ‖star (B j i) * X j i‖ :=
        Finset.sum_le_sum fun i _ => norm_sum_le _ _
    _ = ∑ i : Fin d, ∑ j : Fin d, ‖B j i‖ * ‖X j i‖ := by
        simp_rw [norm_mul, norm_star]
    _ ≤ ∑ i : Fin d, ∑ j : Fin d, 1 * ‖X j i‖ := by
        apply Finset.sum_le_sum; intro i _
        apply Finset.sum_le_sum; intro j _
        gcongr
        exact (norm_entry_le_opNormMat B j i).trans hB
    _ = ∑ i : Fin d, ∑ j : Fin d, ‖X j i‖ := by simp

lemma traceNormSet_nonempty {d : ℕ} (X : Mat d) :
    {r : ℝ | ∃ B : Mat d, opNormMat B ≤ 1 ∧ r = ‖(Bᴴ * X).trace‖}.Nonempty :=
  ⟨0, 0, by simp [opNormMat_zero], by simp⟩

lemma traceNormSet_bddAbove {d : ℕ} (X : Mat d) :
    BddAbove {r : ℝ | ∃ B : Mat d, opNormMat B ≤ 1 ∧ r = ‖(Bᴴ * X).trace‖} := by
  refine ⟨∑ i : Fin d, ∑ j : Fin d, ‖X j i‖, ?_⟩
  rintro r ⟨B, hB, rfl⟩
  exact norm_trace_conjTranspose_mul_le hB

lemma le_traceNorm {d : ℕ} {B : Mat d} (X : Mat d) (hB : opNormMat B ≤ 1) :
    ‖(Bᴴ * X).trace‖ ≤ traceNorm X :=
  le_csSup (traceNormSet_bddAbove X) ⟨B, hB, rfl⟩

lemma traceNorm_le_iff {d : ℕ} {X : Mat d} {c : ℝ} :
    traceNorm X ≤ c ↔ ∀ B : Mat d, opNormMat B ≤ 1 → ‖(Bᴴ * X).trace‖ ≤ c := by
  constructor
  · intro h B hB
    exact (le_traceNorm X hB).trans h
  · intro h
    apply csSup_le (traceNormSet_nonempty X)
    rintro r ⟨B, hB, rfl⟩
    exact h B hB

lemma traceNorm_nonneg {d : ℕ} (X : Mat d) : 0 ≤ traceNorm X := by
  have h := le_traceNorm (B := 0) X (by simp [opNormMat_zero])
  simpa using h

lemma traceNorm_zero {d : ℕ} : traceNorm (0 : Mat d) = 0 := by
  apply le_antisymm _ (traceNorm_nonneg 0)
  rw [traceNorm_le_iff]
  intro B _
  simp

lemma traceNorm_neg {d : ℕ} (X : Mat d) : traceNorm (-X) = traceNorm X := by
  unfold traceNorm
  congr 1
  ext r
  simp [Matrix.mul_neg, Matrix.trace_neg, norm_neg]

lemma traceNorm_smul {d : ℕ} (c : ℂ) (X : Mat d) :
    traceNorm (c • X) = ‖c‖ * traceNorm X := by
  apply le_antisymm
  · rw [traceNorm_le_iff]
    intro B hB
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (le_traceNorm X hB) (norm_nonneg c)
  · by_cases hc : c = 0
    · simp [hc, traceNorm_zero]
    · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      rw [← le_div_iff₀' hc_pos, traceNorm_le_iff]
      intro B hB
      rw [le_div_iff₀' hc_pos]
      calc ‖c‖ * ‖(Bᴴ * X).trace‖
          = ‖(Bᴴ * (c • X)).trace‖ := by
            rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, norm_mul]
        _ ≤ traceNorm (c • X) := le_traceNorm (c • X) hB

lemma traceNorm_add_le {d : ℕ} (X Y : Mat d) :
    traceNorm (X + Y) ≤ traceNorm X + traceNorm Y := by
  rw [traceNorm_le_iff]
  intro B hB
  rw [Matrix.mul_add, Matrix.trace_add]
  exact (norm_add_le _ _).trans (add_le_add (le_traceNorm X hB) (le_traceNorm Y hB))

lemma traceNorm_sub_le {d : ℕ} (X Y : Mat d) :
    traceNorm (X - Y) ≤ traceNorm X + traceNorm Y := by
  rw [sub_eq_add_neg]
  exact (traceNorm_add_le X (-Y)).trans (by rw [traceNorm_neg])

lemma norm_trace_le_traceNorm {d : ℕ} (X : Mat d) :
    ‖X.trace‖ ≤ traceNorm X := by
  have h := le_traceNorm (B := (1 : Mat d)) X opNormMat_one_le
  simpa using h

lemma norm_entry_le_traceNorm {d : ℕ} (X : Mat d) (i j : Fin d) :
    ‖X i j‖ ≤ traceNorm X := by
  have h := le_traceNorm (B := elemMat i j) X (opNormMat_elemMat_le i j)
  have htr : ((elemMat i j)ᴴ * X).trace = X i j := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      elemMat, Matrix.of_apply]
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hbi; simp [hbi]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · intro a _ haj
      apply Finset.sum_eq_zero
      intro b _
      simp [haj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rwa [htr] at h

lemma traceNorm_le_sum_norm_entries {d : ℕ} (X : Mat d) :
    traceNorm X ≤ ∑ i : Fin d, ∑ j : Fin d, ‖X j i‖ := by
  rw [traceNorm_le_iff]
  intro B hB
  exact norm_trace_conjTranspose_mul_le hB

lemma traceNorm_eq_zero_iff {d : ℕ} (X : Mat d) :
    traceNorm X = 0 ↔ X = 0 := by
  constructor
  · intro h
    ext i j
    have hle := norm_entry_le_traceNorm X i j
    rw [h] at hle
    exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
  · rintro rfl
    exact traceNorm_zero

lemma traceNorm_pos_iff {d : ℕ} (X : Mat d) :
    0 < traceNorm X ↔ X ≠ 0 := by
  constructor
  · intro h h0
    rw [h0, traceNorm_zero] at h
    exact lt_irrefl _ h
  · intro h
    exact lt_of_le_of_ne (traceNorm_nonneg X) (Ne.symm ((traceNorm_eq_zero_iff X).not.mpr h))

/-! ## Section 3: Spectral Formula for Hermitian Matrices & Density Matrices -/

lemma traceNorm_of_isHermitian {d : ℕ} {Y : Mat d} (hY : Y.IsHermitian) :
    traceNorm Y = ∑ i : Fin d, |hY.eigenvalues i| := by
  set U : Mat d := hY.eigenvectorUnitary.1
  have hU_mem : U ∈ Matrix.unitaryGroup (Fin d) ℂ := hY.eigenvectorUnitary.2
  have hU_mul_star : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU_mem
  have hU_star_mul : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU_mem
  have hU_norm : opNormMat U ≤ 1 := opNormMat_unitary_le hU_mem
  have hU_star_norm : opNormMat Uᴴ ≤ 1 := by
    rw [opNormMat_conjTranspose]; exact hU_norm
  set D : Mat d := Matrix.diagonal (fun i : Fin d => (hY.eigenvalues i : ℂ))
  have hspec : Y = U * D * Uᴴ := by
    simpa [U, D, Function.comp_def] using hY.spectral_theorem
  apply le_antisymm
  · -- Upper bound
    rw [traceNorm_le_iff]
    intro B hB
    set C : Mat d := Uᴴ * Bᴴ * U
    have hC_norm : opNormMat C ≤ 1 := by
      have hB_star : opNormMat Bᴴ ≤ 1 := by rwa [opNormMat_conjTranspose]
      have h1 : opNormMat (Uᴴ * Bᴴ) ≤ 1 := by
        calc opNormMat (Uᴴ * Bᴴ) ≤ opNormMat Uᴴ * opNormMat Bᴴ := opNormMat_mul_le _ _
          _ ≤ 1 * 1 := mul_le_mul hU_star_norm hB_star (opNormMat_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      calc opNormMat (Uᴴ * Bᴴ * U)
          ≤ opNormMat (Uᴴ * Bᴴ) * opNormMat U := opNormMat_mul_le _ _
        _ ≤ 1 * 1 := mul_le_mul h1 hU_norm (opNormMat_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have htr : (Bᴴ * Y).trace = ∑ i : Fin d, C i i * (hY.eigenvalues i : ℂ) := by
      conv_lhs => rw [hspec]
      have hcyc : (Bᴴ * (U * D * Uᴴ)).trace = (C * D).trace := by
        calc (Bᴴ * (U * D * Uᴴ)).trace
            = ((Bᴴ * U * D) * Uᴴ).trace := by simp only [Matrix.mul_assoc]
          _ = (Uᴴ * (Bᴴ * U * D)).trace := Matrix.trace_mul_comm _ _
          _ = (C * D).trace := by simp only [C, Matrix.mul_assoc]
      rw [hcyc]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, D, Matrix.diagonal_apply,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [htr]
    calc ‖∑ i : Fin d, C i i * (hY.eigenvalues i : ℂ)‖
        ≤ ∑ i : Fin d, ‖C i i * (hY.eigenvalues i : ℂ)‖ := norm_sum_le _ _
      _ = ∑ i : Fin d, ‖C i i‖ * |hY.eigenvalues i| := by
          simp_rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ∑ i : Fin d, 1 * |hY.eigenvalues i| := by
          apply Finset.sum_le_sum; intro i _
          exact mul_le_mul_of_nonneg_right ((norm_entry_le_opNormMat C i i).trans hC_norm)
            (abs_nonneg _)
      _ = ∑ i : Fin d, |hY.eigenvalues i| := by simp
  · -- Lower bound: plug in B = U * diag(sign λ) * Uᴴ
    set s : Fin d → ℂ := fun i => if 0 ≤ hY.eigenvalues i then (1 : ℂ) else (-1 : ℂ)
    set S : Mat d := Matrix.diagonal s
    set B : Mat d := U * S * Uᴴ
    have hS_norm : opNormMat S ≤ 1 := by
      apply opNormMat_diagonal_le s zero_le_one
      intro i
      simp only [s]
      split_ifs <;> simp
    have hB_norm : opNormMat B ≤ 1 := by
      have h1 : opNormMat (U * S) ≤ 1 := by
        calc opNormMat (U * S) ≤ opNormMat U * opNormMat S := opNormMat_mul_le _ _
          _ ≤ 1 * 1 := mul_le_mul hU_norm hS_norm (opNormMat_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      calc opNormMat (U * S * Uᴴ)
          ≤ opNormMat (U * S) * opNormMat Uᴴ := opNormMat_mul_le _ _
        _ ≤ 1 * 1 := mul_le_mul h1 hU_star_norm (opNormMat_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hB_herm : Bᴴ = B := by
      simp only [B, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      have hS_herm : Sᴴ = S := by
        ext i j
        simp only [S, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
        by_cases hij : j = i
        · subst hij
          simp only [↓reduceIte, s]
          split_ifs <;> simp
        · simp [hij, Ne.symm hij]
      rw [hS_herm]
    have htr : (Bᴴ * Y).trace = (∑ i : Fin d, |hY.eigenvalues i| : ℝ) := by
      rw [hB_herm]
      conv_lhs => rw [hspec]
      have hprod : (U * S * Uᴴ) * (U * D * Uᴴ) = U * (S * D) * Uᴴ := by
        calc (U * S * Uᴴ) * (U * D * Uᴴ)
            = U * S * (Uᴴ * U) * D * Uᴴ := by simp only [Matrix.mul_assoc]
          _ = U * (S * D) * Uᴴ := by rw [hU_star_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      rw [hprod, Matrix.trace_mul_comm (U * (S * D)) Uᴴ, ← Matrix.mul_assoc Uᴴ U,
        hU_star_mul, Matrix.one_mul]
      simp only [S, D, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Complex.ofReal_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [s]
      split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · push_neg at h
        rw [neg_one_mul, abs_of_neg h, Complex.ofReal_neg]
    have hle := le_traceNorm Y hB_norm
    rw [htr, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _)] at hle
    exact hle

lemma trace_eq_sum_eigenvalues {d : ℕ} {Y : Mat d} (hY : Y.IsHermitian) :
    Y.trace = ∑ i : Fin d, (hY.eigenvalues i : ℂ) := by
  set U : Mat d := hY.eigenvectorUnitary.1
  have hU_star_mul : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hY.eigenvectorUnitary.2
  have hspec : Y = U * Matrix.diagonal (fun i : Fin d => (hY.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [U, Function.comp_def] using hY.spectral_theorem
  conv_lhs => rw [hspec]
  rw [Matrix.trace_mul_comm (U * Matrix.diagonal _) Uᴴ, ← Matrix.mul_assoc Uᴴ U,
    hU_star_mul, Matrix.one_mul, Matrix.trace_diagonal]

lemma traceNorm_of_isDensityMatrix {d : ℕ} {ρ : Mat d} (hρ : IsDensityMatrix ρ) :
    traceNorm ρ = 1 := by
  have hH : ρ.IsHermitian := hρ.1.isHermitian
  rw [traceNorm_of_isHermitian hH]
  have hnonneg : ∀ i : Fin d, |hH.eigenvalues i| = hH.eigenvalues i := fun i =>
    abs_of_nonneg (hρ.1.eigenvalues_nonneg i)
  simp_rw [hnonneg]
  have htr := trace_eq_sum_eigenvalues hH
  rw [hρ.2] at htr
  have hre := congrArg Complex.re htr
  simpa using hre.symm

/-! ## Section 4: Jordan Decomposition for Traceless Hermitian Matrices -/

lemma jordan_decomposition_traceless_hermitian {d : ℕ} {Y : Mat d}
    (hY_tr : Y.trace = 0) (hY_herm : Y.IsHermitian) (hY_ne : Y ≠ 0) :
    ∃ σ₁ σ₂ : Mat d,
      IsDensityMatrix σ₁ ∧ IsDensityMatrix σ₂ ∧
      Y = ((traceNorm Y / 2 : ℝ) : ℂ) • (σ₁ - σ₂) := by
  set U : Mat d := hY_herm.eigenvectorUnitary.1
  have hU_star_mul : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hY_herm.eigenvectorUnitary.2
  set lam : Fin d → ℝ := hY_herm.eigenvalues
  set lam_p : Fin d → ℝ := fun i => max (lam i) 0
  set lam_m : Fin d → ℝ := fun i => max (-lam i) 0
  have hsplit : ∀ i, lam i = lam_p i - lam_m i := fun i => by
    simp only [lam_p, lam_m]
    rcases le_total (lam i) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
  have habs : ∀ i, |lam i| = lam_p i + lam_m i := fun i => by
    simp only [lam_p, lam_m]
    rcases le_total (lam i) 0 with h | h
    · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
    · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
  have hsum_lam : ∑ i : Fin d, lam i = 0 := by
    have htr := trace_eq_sum_eigenvalues hY_herm
    rw [hY_tr] at htr
    have hre := congrArg Complex.re htr
    simpa [lam] using hre.symm
  have hsum_abs : ∑ i : Fin d, |lam i| = traceNorm Y := (traceNorm_of_isHermitian hY_herm).symm
  have hsum_diff : ∑ i : Fin d, lam_p i - ∑ i : Fin d, lam_m i = 0 := by
    rw [← Finset.sum_sub_distrib]
    simpa only [← hsplit] using hsum_lam
  have hsum_add : ∑ i : Fin d, lam_p i + ∑ i : Fin d, lam_m i = traceNorm Y := by
    rw [← Finset.sum_add_distrib]
    simpa only [← habs] using hsum_abs
  set c : ℝ := traceNorm Y / 2
  have hc_def : c = traceNorm Y / 2 := rfl
  have hc_pos : 0 < c := by
    have hpos : 0 < traceNorm Y := (traceNorm_pos_iff Y).mpr hY_ne
    linarith
  have hsum_p : ∑ i : Fin d, lam_p i = c := by linarith
  have hsum_m : ∑ i : Fin d, lam_m i = c := by linarith
  set σ₁ : Mat d := U * Matrix.diagonal (fun i => ((lam_p i / c : ℝ) : ℂ)) * Uᴴ
  set σ₂ : Mat d := U * Matrix.diagonal (fun i => ((lam_m i / c : ℝ) : ℂ)) * Uᴴ
  have hσ₁_psd : σ₁.PosSemidef := by
    apply Matrix.PosSemidef.mul_mul_conjTranspose_same
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    rw [RCLike.nonneg_iff]
    exact ⟨by simpa using div_nonneg (le_max_right _ _) (le_of_lt hc_pos), by simp⟩
  have hσ₂_psd : σ₂.PosSemidef := by
    apply Matrix.PosSemidef.mul_mul_conjTranspose_same
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    rw [RCLike.nonneg_iff]
    exact ⟨by simpa using div_nonneg (le_max_right _ _) (le_of_lt hc_pos), by simp⟩
  have hσ₁_tr : σ₁.trace = 1 := by
    simp only [σ₁]
    rw [Matrix.trace_mul_comm (U * Matrix.diagonal _) Uᴴ, ← Matrix.mul_assoc Uᴴ U,
      hU_star_mul, Matrix.one_mul, Matrix.trace_diagonal, ← Complex.ofReal_sum,
      ← Finset.sum_div, hsum_p, div_self (ne_of_gt hc_pos), Complex.ofReal_one]
  have hσ₂_tr : σ₂.trace = 1 := by
    simp only [σ₂]
    rw [Matrix.trace_mul_comm (U * Matrix.diagonal _) Uᴴ, ← Matrix.mul_assoc Uᴴ U,
      hU_star_mul, Matrix.one_mul, Matrix.trace_diagonal, ← Complex.ofReal_sum,
      ← Finset.sum_div, hsum_m, div_self (ne_of_gt hc_pos), Complex.ofReal_one]
  refine ⟨σ₁, σ₂, ⟨hσ₁_psd, hσ₁_tr⟩, ⟨hσ₂_psd, hσ₂_tr⟩, ?_⟩
  have hspec : Y = U * Matrix.diagonal (fun i => (lam i : ℂ)) * Uᴴ := by
    simpa [U, lam, Function.comp_def] using hY_herm.spectral_theorem
  have hdiag_eq :
      Matrix.diagonal (fun i : Fin d => (lam i : ℂ)) =
        (c : ℂ) • (Matrix.diagonal (fun i : Fin d => ((lam_p i / c : ℝ) : ℂ)) -
          Matrix.diagonal (fun i : Fin d => ((lam_m i / c : ℝ) : ℂ))) := by
    ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.diagonal_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      rw [← Complex.ofReal_sub, ← Complex.ofReal_mul]
      congr 1
      rw [hsplit i]
      field_simp [ne_of_gt hc_pos]
    · simp [hij]
  calc Y = U * Matrix.diagonal (fun i => (lam i : ℂ)) * Uᴴ := hspec
    _ = U * ((c : ℂ) • (Matrix.diagonal (fun i => ((lam_p i / c : ℝ) : ℂ)) -
          Matrix.diagonal (fun i => ((lam_m i / c : ℝ) : ℂ)))) * Uᴴ := by rw [hdiag_eq]
    _ = (c : ℂ) • (σ₁ - σ₂) := by
          simp only [σ₁, σ₂, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul]

/-! ## Section 5: Properties of `opNormTrace` and `opNormTraceSa` -/

lemma matrix_eq_sum_single {d : ℕ} (X : Mat d) :
    X = ∑ a : Fin d, ∑ b : Fin d, X a b • elemMat a b := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, elemMat, Matrix.of_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hbj; simp [Ne.symm hbj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · intro a _ hai
    apply Finset.sum_eq_zero
    intro b _
    simp [Ne.symm hai]
  · intro hi; exact absurd (Finset.mem_univ i) hi

lemma traceNorm_sum_le {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Mat d) :
    traceNorm (∑ k ∈ s, f k) ≤ ∑ k ∈ s, traceNorm (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [traceNorm_zero]
  | @insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk]
    exact (traceNorm_add_le _ _).trans (add_le_add_left ih _)

lemma traceNorm_linearMap_le_const {d : ℕ} (Φ : Mat d →ₗ[ℂ] Mat d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : Mat d, traceNorm (Φ X) ≤ C * traceNorm X := by
  let C : ℝ := ∑ a : Fin d, ∑ b : Fin d, traceNorm (Φ (elemMat a b))
  refine ⟨C, Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => traceNorm_nonneg _, ?_⟩
  intro X
  have hΦX : Φ X = ∑ a : Fin d, ∑ b : Fin d, X a b • Φ (elemMat a b) := by
    conv_lhs => rw [matrix_eq_sum_single X]
    simp only [map_sum, map_smul]
  rw [hΦX]
  have h1 : traceNorm (∑ a : Fin d, ∑ b : Fin d, X a b • Φ (elemMat a b)) ≤
      ∑ a : Fin d, traceNorm (∑ b : Fin d, X a b • Φ (elemMat a b)) :=
    traceNorm_sum_le _ _
  have h2 : ∑ a : Fin d, traceNorm (∑ b : Fin d, X a b • Φ (elemMat a b)) ≤
      ∑ a : Fin d, ∑ b : Fin d, traceNorm (X a b • Φ (elemMat a b)) :=
    Finset.sum_le_sum fun a _ => traceNorm_sum_le _ _
  have h3 : ∑ a : Fin d, ∑ b : Fin d, traceNorm (X a b • Φ (elemMat a b)) ≤
      ∑ a : Fin d, ∑ b : Fin d, traceNorm X * traceNorm (Φ (elemMat a b)) := by
    apply Finset.sum_le_sum; intro a _
    apply Finset.sum_le_sum; intro b _
    rw [traceNorm_smul]
    exact mul_le_mul_of_nonneg_right (norm_entry_le_traceNorm X a b) (traceNorm_nonneg _)
  have h4 : ∑ a : Fin d, ∑ b : Fin d, traceNorm X * traceNorm (Φ (elemMat a b)) =
      C * traceNorm X := by
    simp only [C, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    exact mul_comm _ _
  exact (h1.trans (h2.trans h3)).trans_eq h4

lemma opNormTraceSet_nonempty {d : ℕ} (Φ : Mat d →ₗ[ℂ] Mat d) :
    {r : ℝ | ∃ X : Mat d, traceNorm X ≤ 1 ∧ r = traceNorm (Φ X)}.Nonempty :=
  ⟨0, 0, by simp [traceNorm_zero], by simp [traceNorm_zero]⟩

lemma opNormTraceSet_bddAbove {d : ℕ} (Φ : Mat d →ₗ[ℂ] Mat d) :
    BddAbove {r : ℝ | ∃ X : Mat d, traceNorm X ≤ 1 ∧ r = traceNorm (Φ X)} := by
  obtain ⟨C, hC_nn, hC⟩ := traceNorm_linearMap_le_const Φ
  refine ⟨C, ?_⟩
  rintro r ⟨X, hX, rfl⟩
  calc traceNorm (Φ X) ≤ C * traceNorm X := hC X
    _ ≤ C * 1 := mul_le_mul_of_nonneg_left hX hC_nn
    _ = C := mul_one C

lemma opNormTrace_nonneg {d : ℕ} (Φ : Mat d →ₗ[ℂ] Mat d) : 0 ≤ opNormTrace Φ := by
  have h : (0 : ℝ) ∈ {r : ℝ | ∃ X : Mat d, traceNorm X ≤ 1 ∧ r = traceNorm (Φ X)} :=
    ⟨0, by simp [traceNorm_zero], by simp [traceNorm_zero]⟩
  exact le_csSup (opNormTraceSet_bddAbove Φ) h

lemma traceNorm_map_le_opNormTrace {d : ℕ} (Φ : Mat d →ₗ[ℂ] Mat d) (X : Mat d) :
    traceNorm (Φ X) ≤ opNormTrace Φ * traceNorm X := by
  by_cases hX : X = 0
  · simp [hX, traceNorm_zero]
  · have hpos : 0 < traceNorm X := (traceNorm_pos_iff X).mpr hX
    set Y : Mat d := ((traceNorm X)⁻¹ : ℂ) • X
    have hY_norm : traceNorm Y ≤ 1 := by
      rw [traceNorm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hpos, inv_mul_cancel₀ (ne_of_gt hpos)]
    have hle : traceNorm (Φ Y) ≤ opNormTrace Φ :=
      le_csSup (opNormTraceSet_bddAbove Φ) ⟨Y, hY_norm, rfl⟩
    rw [map_smul, traceNorm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hpos] at hle
    calc traceNorm (Φ X)
        = ((traceNorm X)⁻¹ * traceNorm (Φ X)) * traceNorm X := by
          field_simp [ne_of_gt hpos]
      _ ≤ opNormTrace Φ * traceNorm X := by gcongr

lemma opNormTrace_le_iff {d : ℕ} {Φ : Mat d →ₗ[ℂ] Mat d} {c : ℝ} :
    opNormTrace Φ ≤ c ↔ ∀ X : Mat d, traceNorm X ≤ 1 → traceNorm (Φ X) ≤ c := by
  constructor
  · intro h X hX
    exact (le_csSup (opNormTraceSet_bddAbove Φ) ⟨X, hX, rfl⟩).trans h
  · intro h
    apply csSup_le (opNormTraceSet_nonempty Φ)
    rintro r ⟨X, hX, rfl⟩
    exact h X hX

lemma opNormTrace_smul {d : ℕ} (c : ℂ) (Φ : Mat d →ₗ[ℂ] Mat d) :
    opNormTrace (c • Φ) = ‖c‖ * opNormTrace Φ := by
  apply le_antisymm
  · rw [opNormTrace_le_iff]
    intro X hX
    simp only [LinearMap.smul_apply, traceNorm_smul]
    calc ‖c‖ * traceNorm (Φ X)
        ≤ ‖c‖ * (opNormTrace Φ * traceNorm X) :=
          mul_le_mul_of_nonneg_left (traceNorm_map_le_opNormTrace Φ X) (norm_nonneg c)
      _ ≤ ‖c‖ * (opNormTrace Φ * 1) := by
          gcongr
          exact opNormTrace_nonneg Φ
      _ = ‖c‖ * opNormTrace Φ := by ring
  · by_cases hc : c = 0
    · simp [hc, opNormTrace_nonneg]
    · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      rw [← le_div_iff₀' hc_pos, opNormTrace_le_iff]
      intro X hX
      rw [le_div_iff₀' hc_pos]
      have hle : traceNorm ((c • Φ) X) ≤ opNormTrace (c • Φ) :=
        le_csSup (opNormTraceSet_bddAbove (c • Φ)) ⟨X, hX, rfl⟩
      simpa [LinearMap.smul_apply, traceNorm_smul] using hle

lemma opNormTraceSaSet_nonempty {d : ℕ} (Φ : Mat d →ₗ[ℂ] Mat d) :
    {r : ℝ | ∃ X : Mat d, X.trace = 0 ∧ X.IsHermitian ∧ traceNorm X ≤ 1 ∧
      r = traceNorm (Φ X)}.Nonempty :=
  ⟨0, 0, by simp [Matrix.trace_zero], Matrix.isHermitian_zero, by simp [traceNorm_zero],
    by simp [traceNorm_zero]⟩

lemma opNormTraceSaSet_bddAbove {d : ℕ} (Φ : Mat d →ₗ[ℂ] Mat d) :
    BddAbove {r : ℝ | ∃ X : Mat d, X.trace = 0 ∧ X.IsHermitian ∧ traceNorm X ≤ 1 ∧
      r = traceNorm (Φ X)} := by
  refine ⟨opNormTrace Φ, ?_⟩
  rintro r ⟨X, _, _, hX, rfl⟩
  exact le_csSup (opNormTraceSet_bddAbove Φ) ⟨X, hX, rfl⟩

lemma le_opNormTraceSa {d : ℕ} {Φ : Mat d →ₗ[ℂ] Mat d} {X : Mat d}
    (hX_tr : X.trace = 0) (hX_herm : X.IsHermitian) (hX_norm : traceNorm X ≤ 1) :
    traceNorm (Φ X) ≤ opNormTraceSa Φ :=
  le_csSup (opNormTraceSaSet_bddAbove Φ) ⟨X, hX_tr, hX_herm, hX_norm, rfl⟩

/-! ## Section 6: GKSL Properties & Depolarizing GKSL -/

lemma gkslGenerator_isHermiticityPreserving {d m : ℕ} {H : Mat d} (hH : H.IsHermitian)
    (L : Fin m → Mat d) : IsHermiticityPreserving (gkslGenerator H L) := by
  intro X
  simp only [gkslGenerator, LinearMap.coe_mk, AddHom.coe_mk, Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_sum, Matrix.conjTranspose_conjTranspose]
  have hH_eq : Hᴴ = H := hH.eq
  have h1 : star (-Complex.I) • (Xᴴ * Hᴴ - Hᴴ * Xᴴ) = (-Complex.I) • (H * Xᴴ - Xᴴ * H) := by
    rw [hH_eq]
    have hst : star (-Complex.I) = Complex.I := by simp
    rw [hst]
    ext i j
    simp [Matrix.sub_apply, smul_eq_mul]
    ring
  have h2 :
      (∑ x : Fin m, (L x * Xᴴ * (L x)ᴴ -
        star (1 / 2 : ℂ) • (Xᴴ * ((L x)ᴴ * L x) + (L x)ᴴ * L x * Xᴴ))) =
      ∑ k : Fin m, (L k * Xᴴ * (L k)ᴴ -
        (1 / 2 : ℂ) • ((L k)ᴴ * L k * Xᴴ + Xᴴ * (L k)ᴴ * L k)) := by
    apply Finset.sum_congr rfl
    intro k _
    have hhalf : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by norm_num
    rw [hhalf, add_comm (Xᴴ * ((L k)ᴴ * L k))]
    simp only [Matrix.mul_assoc]
  rw [h1]
  congr 1
  simpa only [Matrix.mul_assoc] using h2

lemma IsGKSL.isTraceAnnihilating {d : ℕ} {Φ : Mat d →ₗ[ℂ] Mat d} (hΦ : IsGKSL Φ) :
    IsTraceAnnihilating Φ := by
  rcases hΦ with ⟨m, H, L, _, rfl⟩
  exact gkslGenerator_trace_zero H L

lemma IsGKSL.isHermiticityPreserving {d : ℕ} {Φ : Mat d →ₗ[ℂ] Mat d} (hΦ : IsGKSL Φ) :
    IsHermiticityPreserving Φ := by
  rcases hΦ with ⟨m, H, L, hH, rfl⟩
  exact gkslGenerator_isHermiticityPreserving hH L

lemma IsGKSL.zero {d : ℕ} : IsGKSL (0 : Mat d →ₗ[ℂ] Mat d) := by
  refine ⟨0, 0, Fin.elim0, Matrix.isHermitian_zero, ?_⟩
  ext X i j
  simp [gkslGenerator]

lemma IsGKSL.smul_nonneg {d : ℕ} {c : ℝ} (hc : 0 ≤ c) {Φ : Mat d →ₗ[ℂ] Mat d}
    (hΦ : IsGKSL Φ) : IsGKSL ((c : ℂ) • Φ) := by
  rcases hΦ with ⟨m, H, L, hH, rfl⟩
  refine ⟨m, (c : ℂ) • H, fun k => (Real.sqrt c : ℂ) • L k, ?_, ?_⟩
  · change ((c : ℂ) • H)ᴴ = (c : ℂ) • H
    simp [Matrix.conjTranspose_smul, hH.eq]
  · ext X i j
    have hsq : (Real.sqrt c : ℂ) * (Real.sqrt c : ℂ) = (c : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hc]
    have hstar : star (Real.sqrt c : ℂ) = (Real.sqrt c : ℂ) := by simp
    simp only [LinearMap.smul_apply, gkslGenerator, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.conjTranspose_smul, hstar, Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_add,
      Finset.smul_sum, smul_smul, hsq]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.sum_apply,
      smul_eq_mul]
    ring_nf
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    ring

lemma PrimitiveLindbladian.isHermiticityPreserving {d : ℕ} (PL : PrimitiveLindbladian d) :
    IsHermiticityPreserving PL.L :=
  PL.isGKSL.isHermiticityPreserving

lemma PrimitiveLindbladian.L_drazinMap_of_trace_zero {d : ℕ} (PL : PrimitiveLindbladian d)
    {X : Mat d} (hX : X.trace = 0) : PL.L (PL.drazinMap X) = X := by
  have hsub : X - X.trace • PL.ρ_s = X := by simp [hX]
  have h1 : PL.restricted (PL.restricted.symm ⟨X, hX⟩) = ⟨X, hX⟩ :=
    PL.restricted.apply_symm_apply ⟨X, hX⟩
  have hval := congrArg Subtype.val h1
  change PL.L (PL.restricted.symm ⟨X, hX⟩).1 = X at hval
  have heq : PL.drazinMap X = (PL.restricted.symm ⟨X, hX⟩).1 := by
    simp only [PrimitiveLindbladian.drazinMap, LinearMap.coe_mk, AddHom.coe_mk]
    congr 2
    exact Subtype.ext hsub
  rw [heq]
  exact hval

lemma depolarizingGKSL_isGKSL {d : ℕ} {σ : Mat d} (hσ : IsDensityMatrix σ) :
    IsGKSL (depolarizingGKSL σ) := by
  have hH : σ.IsHermitian := hσ.1.isHermitian
  set U : Mat d := hH.eigenvectorUnitary.1
  have hU_mem : U ∈ Matrix.unitaryGroup (Fin d) ℂ := hH.eigenvectorUnitary.2
  have hU_mul_star : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU_mem
  have hU_star_mul : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU_mem
  set p : Fin d → ℝ := hH.eigenvalues
  have hp_nn : ∀ j, 0 ≤ p j := fun j => hσ.1.eigenvalues_nonneg j
  have hp_sum : ∑ j : Fin d, (p j : ℂ) = 1 := by
    rw [← trace_eq_sum_eigenvalues hH, hσ.2]
  have hσ_entry : ∀ a b : Fin d, σ a b = ∑ j : Fin d, (p j : ℂ) * U a j * star (U b j) := by
    intro a b
    have hspec : σ = U * Matrix.diagonal (fun j : Fin d => (p j : ℂ)) * Uᴴ := by
      simpa [U, p, Function.comp_def] using hH.spectral_theorem
    conv_lhs => rw [hspec]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    apply Finset.sum_congr rfl
    intro j _
    ring
  -- Define jump operators L (j, k) = √(p j / 2) • |u_j⟩⟨u_k|
  let L_pair : Fin d × Fin d → Mat d := fun jk =>
    Matrix.of fun a b => (Real.sqrt (p jk.1 / 2) : ℂ) * U a jk.1 * star (U b jk.2)
  let L : Fin (d * d) → Mat d := fun α => L_pair (finProdFinEquiv.symm α)
  refine ⟨d * d, 0, L, Matrix.isHermitian_zero, ?_⟩
  ext X a b
  simp only [depolarizingGKSL, gkslGenerator, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.zero_mul, Matrix.mul_zero, sub_self, smul_zero, zero_add]
  -- Reindex the Fin (d * d) sum to Fin d × Fin d via finProdFinEquiv.symm
  have hreindex :
      (∑ α : Fin (d * d),
        (L α * X * (L α)ᴴ - (1 / 2 : ℂ) • ((L α)ᴴ * L α * X + X * (L α)ᴴ * L α))) =
      ∑ jk : Fin d × Fin d,
        (L_pair jk * X * (L_pair jk)ᴴ -
          (1 / 2 : ℂ) • ((L_pair jk)ᴴ * L_pair jk * X + X * (L_pair jk)ᴴ * L_pair jk)) :=
    Fintype.sum_equiv finProdFinEquiv.symm _ _ (fun _ => rfl)
  rw [hreindex, Finset.sum_sub_distrib, ← Finset.smul_sum, Finset.sum_add_distrib]
  -- Compute ∑_{j,k} L_{j,k} X L_{j,k}ᴴ = (1/2) • X.trace • σ
  have hterm1 :
      (∑ jk : Fin d × Fin d, L_pair jk * X * (L_pair jk)ᴴ) =
        (1 / 2 : ℂ) • (X.trace • σ) := by
    ext x y
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.smul_apply, smul_eq_mul, L_pair, Matrix.of_apply]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ j k : Fin d,
        (∑ r : Fin d, (∑ s : Fin d,
          ((Real.sqrt (p j / 2) : ℂ) * U x j * star (U s k)) * X s r) *
          star ((Real.sqrt (p j / 2) : ℂ) * U y j * star (U r k))) =
        ((p j : ℂ) / 2) * U x j * star (U y j) *
          (∑ r : Fin d, ∑ s : Fin d, X s r * (U r k * star (U s k))) := by
      intro j k
      have hsq : (Real.sqrt (p j / 2) : ℂ) * star (Real.sqrt (p j / 2) : ℂ) = (p j : ℂ) / 2 := by
        simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
          Real.mul_self_sqrt (div_nonneg (hp_nn j) zero_le_two), Complex.ofReal_div,
          Complex.ofReal_ofNat]
      simp_rw [star_mul, star_star, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro r _
      apply Finset.sum_congr rfl; intro s _
      calc (Real.sqrt (p j / 2) : ℂ) * U x j * star (U s k) * X s r *
            (U r k * (star (U y j) * star (Real.sqrt (p j / 2) : ℂ)))
          = ((Real.sqrt (p j / 2) : ℂ) * star (Real.sqrt (p j / 2) : ℂ)) *
            U x j * star (U y j) * (X s r * (U r k * star (U s k))) := by ring
        _ = (p j : ℂ) / 2 * U x j * star (U y j) * (X s r * (U r k * star (U s k))) := by
            rw [hsq]
    simp_rw [hinner, ← Finset.mul_sum]
    have hsum_k :
        (∑ k : Fin d, ∑ r : Fin d, ∑ s : Fin d, X s r * (U r k * star (U s k))) = X.trace := by
      rw [Finset.sum_comm]
      have hswap : ∀ r : Fin d,
          (∑ k : Fin d, ∑ s : Fin d, X s r * (U r k * star (U s k))) =
            ∑ s : Fin d, X s r * (∑ k : Fin d, U r k * star (U s k)) := by
        intro r
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro s _
        rw [Finset.mul_sum]
      simp_rw [hswap]
      have horth : ∀ r s : Fin d, (∑ k : Fin d, U r k * star (U s k)) = (1 : Mat d) r s := by
        intro r s
        have := congr_fun (congr_fun hU_mul_star r) s
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using this
      simp only [horth, Matrix.one_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rfl
    simp_rw [hsum_k]
    rw [hσ_entry x y, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    ring
  -- Compute ∑_{j,k} L_{j,k}ᴴ * L_{j,k} = (1/2) • 1
  have hsum_LstarL :
      (∑ jk : Fin d × Fin d, (L_pair jk)ᴴ * L_pair jk) = (1 / 2 : ℂ) • (1 : Mat d) := by
    ext x y
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.smul_apply, smul_eq_mul, L_pair, Matrix.of_apply]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ j k : Fin d,
        (∑ r : Fin d, star ((Real.sqrt (p j / 2) : ℂ) * U r j * star (U x k)) *
          ((Real.sqrt (p j / 2) : ℂ) * U r j * star (U y k))) =
        ((p j : ℂ) / 2) * (U x k * star (U y k)) * (∑ r : Fin d, star (U r j) * U r j) := by
      intro j k
      have hsq : star (Real.sqrt (p j / 2) : ℂ) * (Real.sqrt (p j / 2) : ℂ) = (p j : ℂ) / 2 := by
        simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
          Real.mul_self_sqrt (div_nonneg (hp_nn j) zero_le_two), Complex.ofReal_div,
          Complex.ofReal_ofNat]
      simp_rw [star_mul, star_star, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro r _
      calc U x k * (star (U r j) * star (Real.sqrt (p j / 2) : ℂ)) *
            ((Real.sqrt (p j / 2) : ℂ) * U r j * star (U y k))
          = (star (Real.sqrt (p j / 2) : ℂ) * (Real.sqrt (p j / 2) : ℂ)) *
            (U x k * star (U y k)) * (star (U r j) * U r j) := by ring
        _ = (p j : ℂ) / 2 * (U x k * star (U y k)) * (star (U r j) * U r j) := by rw [hsq]
    simp_rw [hinner]
    have hcol : ∀ j : Fin d, (∑ r : Fin d, star (U r j) * U r j) = 1 := by
      intro j
      have := congr_fun (congr_fun hU_star_mul j) j
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using this
    simp_rw [hcol, mul_one, ← Finset.mul_sum]
    have hrow : (∑ k : Fin d, U x k * star (U y k)) = (1 : Mat d) x y := by
      have := congr_fun (congr_fun hU_mul_star x) y
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using this
    simp_rw [hrow, ← Finset.sum_mul, ← Finset.sum_div, hp_sum]
  have hterm2 :
      (∑ jk : Fin d × Fin d, (L_pair jk)ᴴ * L_pair jk * X) = (1 / 2 : ℂ) • X := by
    rw [← Finset.sum_mul, hsum_LstarL, Matrix.smul_mul, Matrix.one_mul]
  have hterm3 :
      (∑ jk : Fin d × Fin d, X * (L_pair jk)ᴴ * L_pair jk) = (1 / 2 : ℂ) • X := by
    simp_rw [Matrix.mul_assoc]
    rw [← Finset.mul_sum, hsum_LstarL, Matrix.mul_smul, Matrix.mul_one]
  rw [hterm1, hterm2, hterm3]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

lemma depolarizingGKSL_opNormTrace_le_one {d : ℕ} {σ : Mat d} (hσ : IsDensityMatrix σ) :
    opNormTrace (depolarizingGKSL σ) ≤ 1 := by
  rw [opNormTrace_le_iff]
  intro X hX
  simp only [depolarizingGKSL, LinearMap.coe_mk, AddHom.coe_mk, traceNorm_smul]
  have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [hhalf]
  have htri : traceNorm (X.trace • σ - X) ≤ traceNorm (X.trace • σ) + traceNorm X :=
    traceNorm_sub_le _ _
  rw [traceNorm_smul, traceNorm_of_isDensityMatrix hσ, mul_one] at htri
  have htr_le : ‖X.trace‖ ≤ traceNorm X := norm_trace_le_traceNorm X
  linarith

end QIMP.PseudospectrumStability

end
