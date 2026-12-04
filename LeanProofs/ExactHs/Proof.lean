import LeanProofs.ExactHs.Spec
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Formal Proof: Lemma `lem:exact-hs` (Exact control of `h_s` in KMS–Fisher norm)

Proves `QIMP.ExactHs.target_theorem : QIMP.ExactHs.TargetProp` and the mandatory non-vacuity
witness `QIMP.ExactHs.hypotheses_satisfiable : QIMP.ExactHs.WitnessProp` against the locked
specification in `Spec.lean`.
-/

open scoped Matrix
open intervalIntegral

namespace QIMP.ExactHs

/-! ### Complex and Matrix Trace Helpers -/

private lemma re_star_mul_self (z : ℂ) : (star z * z).re = Complex.normSq z := by
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.normSq_apply]
  ring

private lemma re_mul_star_self (z : ℂ) : (z * star z).re = Complex.normSq z := by
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.normSq_apply]
  ring

private lemma re_mul_rclike_ofReal (z : ℂ) (r : ℝ) :
    (z * (RCLike.ofReal r : ℂ)).re = z.re * r := by
  show RCLike.re (z * (RCLike.ofReal r : ℂ)) = RCLike.re z * r
  rw [RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im, mul_zero, sub_zero]

private lemma trace_conjTranspose_mul_self_re {d : ℕ} (Z : Matrix (Fin d) (Fin d) ℂ) :
    ((Zᴴ * Z).trace).re = ∑ i : Fin d, ∑ j : Fin d, Complex.normSq (Z j i) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum, re_star_mul_self]

private lemma trace_conjTranspose_mul_self_mul_diag_re {d : ℕ}
    (Z : Matrix (Fin d) (Fin d) ℂ) (w : Fin d → ℝ) :
    ((Zᴴ * Z * Matrix.diagonal (RCLike.ofReal ∘ w : Fin d → ℂ)).trace).re =
      ∑ i : Fin d, (∑ j : Fin d, Complex.normSq (Z j i)) * w i := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, Function.comp_apply,
    Complex.re_sum, re_mul_rclike_ofReal]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum, re_star_mul_self]

private lemma trace_self_mul_conjTranspose_mul_diag_re {d : ℕ}
    (Z : Matrix (Fin d) (Fin d) ℂ) (w : Fin d → ℝ) :
    ((Z * Zᴴ * Matrix.diagonal (RCLike.ofReal ∘ w : Fin d → ℂ)).trace).re =
      ∑ i : Fin d, (∑ j : Fin d, Complex.normSq (Z i j)) * w i := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, Function.comp_apply,
    Complex.re_sum, re_mul_rclike_ofReal]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum, re_mul_star_self]

private lemma trace_conjTranspose_mul_self_re_pos {d : ℕ}
    {Y : Matrix (Fin d) (Fin d) ℂ} (hY : Y ≠ 0) :
    0 < ((Yᴴ * Y).trace).re := by
  have h_ex : ∃ j₀ i₀ : Fin d, Y j₀ i₀ ≠ 0 := by
    by_contra h
    push_neg at h
    apply hY
    ext j i
    exact h j i
  obtain ⟨j₀, i₀, hYij⟩ := h_ex
  rw [trace_conjTranspose_mul_self_re]
  have hpos : 0 < Complex.normSq (Y j₀ i₀) := Complex.normSq_pos.mpr hYij
  have hle_inner : Complex.normSq (Y j₀ i₀) ≤ ∑ j : Fin d, Complex.normSq (Y j i₀) :=
    Finset.single_le_sum (f := fun j => Complex.normSq (Y j i₀))
      (fun j _ => Complex.normSq_nonneg (Y j i₀)) (Finset.mem_univ j₀)
  have hle_outer : (∑ j : Fin d, Complex.normSq (Y j i₀)) ≤
      ∑ i : Fin d, ∑ j : Fin d, Complex.normSq (Y j i) :=
    Finset.single_le_sum (f := fun i => ∑ j : Fin d, Complex.normSq (Y j i))
      (fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg (Y j i))
      (Finset.mem_univ i₀)
  linarith

private lemma unitary_conj_traces {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ}
    (hM : M.IsHermitian) (Y : Matrix (Fin d) (Fin d) ℂ) :
    let U : Matrix (Fin d) (Fin d) ℂ := (hM.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ);
    let Z : Matrix (Fin d) (Fin d) ℂ := Uᴴ * Y * U;
    let Λ : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal (RCLike.ofReal ∘ hM.eigenvalues);
    (Yᴴ * Y).trace = (Zᴴ * Z).trace ∧
    ((Yᴴ * Y + Y * Yᴴ) * M).trace = ((Zᴴ * Z + Z * Zᴴ) * Λ).trace := by
  intro U Z Λ
  have hU_mul : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hM.eigenvectorUnitary.2
  have hM_spec : M = U * Λ * Uᴴ := hM.spectral_theorem
  have hZ_conj : Zᴴ = Uᴴ * Yᴴ * U := by
    dsimp only [Z]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  have hZ_conj_mul : Zᴴ * Z = Uᴴ * (Yᴴ * Y) * U := by
    calc
      Zᴴ * Z = (Uᴴ * Yᴴ * U) * (Uᴴ * Y * U) := by rw [hZ_conj]
      _ = Uᴴ * Yᴴ * (U * Uᴴ) * Y * U := by simp only [Matrix.mul_assoc]
      _ = Uᴴ * (Yᴴ * Y) * U := by rw [hU_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hZ_mul_conj : Z * Zᴴ = Uᴴ * (Y * Yᴴ) * U := by
    calc
      Z * Zᴴ = (Uᴴ * Y * U) * (Uᴴ * Yᴴ * U) := by rw [hZ_conj]
      _ = Uᴴ * Y * (U * Uᴴ) * Yᴴ * U := by simp only [Matrix.mul_assoc]
      _ = Uᴴ * (Y * Yᴴ) * U := by rw [hU_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hZ_sum : Zᴴ * Z + Z * Zᴴ = Uᴴ * (Yᴴ * Y + Y * Yᴴ) * U := by
    rw [hZ_conj_mul, hZ_mul_conj, Matrix.mul_add, Matrix.add_mul]
  constructor
  · calc
      (Yᴴ * Y).trace = ((U * Uᴴ) * (Yᴴ * Y)).trace := by rw [hU_mul, Matrix.one_mul]
      _ = (U * (Uᴴ * (Yᴴ * Y))).trace := by rw [Matrix.mul_assoc]
      _ = ((Uᴴ * (Yᴴ * Y)) * U).trace := Matrix.trace_mul_comm _ _
      _ = (Zᴴ * Z).trace := by rw [hZ_conj_mul]
  · calc
      ((Yᴴ * Y + Y * Yᴴ) * M).trace
        = ((Yᴴ * Y + Y * Yᴴ) * (U * Λ * Uᴴ)).trace := by rw [hM_spec]
      _ = (((Yᴴ * Y + Y * Yᴴ) * U * Λ) * Uᴴ).trace := by simp only [Matrix.mul_assoc]
      _ = (Uᴴ * ((Yᴴ * Y + Y * Yᴴ) * U * Λ)).trace := Matrix.trace_mul_comm _ _
      _ = ((Uᴴ * (Yᴴ * Y + Y * Yᴴ) * U) * Λ).trace := by simp only [Matrix.mul_assoc]
      _ = ((Zᴴ * Z + Z * Zᴴ) * Λ).trace := by rw [hZ_sum]

/-! ### Entrywise Matrix Interval Integral Helpers -/

private lemma continuous_mat_mul {d : ℕ}
    {f g : ℝ → Matrix (Fin d) (Fin d) ℂ}
    (hf : ∀ i j : Fin d, Continuous (fun t : ℝ => f t i j))
    (hg : ∀ i j : Fin d, Continuous (fun t : ℝ => g t i j)) :
    ∀ i j : Fin d, Continuous (fun t : ℝ => (f t * g t) i j) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact continuous_finset_sum _ fun k _ => (hf i k).mul (hg k j)

private lemma mul_matIntervalIntegral {d : ℕ} (P : Matrix (Fin d) (Fin d) ℂ)
    (f : ℝ → Matrix (Fin d) (Fin d) ℂ) (a b : ℝ)
    (hf : ∀ i j : Fin d, Continuous (fun t : ℝ => f t i j)) :
    P * matIntervalIntegral f a b = matIntervalIntegral (fun t => P * f t) a b := by
  ext i j
  simp only [matIntervalIntegral, Matrix.mul_apply, Matrix.of_apply]
  simp_rw [← intervalIntegral.integral_const_mul]
  exact (intervalIntegral.integral_finset_sum fun k _ =>
    (continuous_const.mul (hf k j)).intervalIntegrable a b).symm

private lemma matIntervalIntegral_mul {d : ℕ}
    (f : ℝ → Matrix (Fin d) (Fin d) ℂ) (Q : Matrix (Fin d) (Fin d) ℂ) (a b : ℝ)
    (hf : ∀ i j : Fin d, Continuous (fun t : ℝ => f t i j)) :
    matIntervalIntegral f a b * Q = matIntervalIntegral (fun t => f t * Q) a b := by
  ext i j
  simp only [matIntervalIntegral, Matrix.mul_apply, Matrix.of_apply]
  simp_rw [← intervalIntegral.integral_mul_const]
  exact (intervalIntegral.integral_finset_sum fun k _ =>
    ((hf i k).mul continuous_const).intervalIntegrable a b).symm

private lemma matIntervalIntegral_add {d : ℕ}
    (f g : ℝ → Matrix (Fin d) (Fin d) ℂ) (a b : ℝ)
    (hf : ∀ i j : Fin d, Continuous (fun t : ℝ => f t i j))
    (hg : ∀ i j : Fin d, Continuous (fun t : ℝ => g t i j)) :
    matIntervalIntegral f a b + matIntervalIntegral g a b =
      matIntervalIntegral (fun t => f t + g t) a b := by
  ext i j
  simp only [matIntervalIntegral, Matrix.add_apply, Matrix.of_apply]
  exact (intervalIntegral.integral_add ((hf i j).intervalIntegrable a b)
    ((hg i j).intervalIntegrable a b)).symm

/-! ### Part (a): Hermitian Symmetry of `M := A * D * A` -/

private lemma partA_hermitian : PartA_Hermitian := by
  intro d A D hA hD
  unfold generatorM Matrix.IsHermitian
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hA.eq, hD.eq, Matrix.mul_assoc]

/-! ### Part (b): Exact KMS–Fisher Trace Identity -/

private lemma partB_traceIdentity : PartB_TraceIdentity := by
  intro d A B D X _hA hB _hD hAB hBA
  dsimp only
  set M : Matrix (Fin d) (Fin d) ℂ := generatorM A D
  set Y : Matrix (Fin d) (Fin d) ℂ := B * X * B
  have hY_conj : Yᴴ = B * Xᴴ * B := by
    dsimp only [Y]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hB.eq, Matrix.mul_assoc]
  have h1 : (Y * Yᴴ * M).trace = (Xᴴ * D * X * (B * B)).trace := by
    calc
      (Y * Yᴴ * M).trace
        = ((B * X * B) * (B * Xᴴ * B) * (A * D * A)).trace := by rw [hY_conj]; rfl
      _ = ((B * X * (B * B) * Xᴴ * (B * A) * D) * A).trace := by simp only [Matrix.mul_assoc]
      _ = ((B * X * (B * B) * Xᴴ * D) * A).trace := by rw [hBA, Matrix.mul_one]
      _ = (A * (B * X * (B * B) * Xᴴ * D)).trace := Matrix.trace_mul_comm _ _
      _ = ((A * B) * (X * (B * B) * (Xᴴ * D))).trace := by simp only [Matrix.mul_assoc]
      _ = ((X * (B * B)) * (Xᴴ * D)).trace := by rw [hAB, Matrix.one_mul]
      _ = ((Xᴴ * D) * (X * (B * B))).trace := Matrix.trace_mul_comm _ _
      _ = (Xᴴ * D * X * (B * B)).trace := by simp only [Matrix.mul_assoc]
  have h2 : (Yᴴ * Y * M).trace = (Xᴴ * (B * B) * X * D).trace := by
    calc
      (Yᴴ * Y * M).trace
        = ((B * Xᴴ * B) * (B * X * B) * (A * D * A)).trace := by rw [hY_conj]; rfl
      _ = ((B * Xᴴ * (B * B) * X * (B * A) * D) * A).trace := by simp only [Matrix.mul_assoc]
      _ = ((B * Xᴴ * (B * B) * X * D) * A).trace := by rw [hBA, Matrix.mul_one]
      _ = (A * (B * Xᴴ * (B * B) * X * D)).trace := Matrix.trace_mul_comm _ _
      _ = ((A * B) * (Xᴴ * (B * B) * X * D)).trace := by simp only [Matrix.mul_assoc]
      _ = (Xᴴ * (B * B) * X * D).trace := by rw [hAB, Matrix.one_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.trace_add, Matrix.add_mul, Matrix.trace_add, h1, h2, add_comm]
  · calc
      (Xᴴ * (B * B) * X * (B * B)).trace
        = ((Xᴴ * B * B * X * B) * B).trace := by simp only [Matrix.mul_assoc]
      _ = (B * (Xᴴ * B * B * X * B)).trace := Matrix.trace_mul_comm _ _
      _ = ((B * Xᴴ * B) * (B * X * B)).trace := by simp only [Matrix.mul_assoc]
      _ = (Yᴴ * Y).trace := by rw [hY_conj]
  · exact Matrix.trace_mul_comm Yᴴ Y

/-! ### Part (c): Spectral Bound, Attainability, Positivity, and Operator-Norm Bound -/

private lemma partC_spectralBound : PartC_SpectralBound := by
  intro d hd A B D _hA _hB _hD hAB hBA hM
  dsimp only
  set M : Matrix (Fin d) (Fin d) ℂ := generatorM A D
  have hd0 : 0 < d := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hd
  set lamMax : ℝ := maxEigenvalue hd0 hM
  have hC1 : ∀ i : Fin d, hM.eigenvalues i ≤ lamMax :=
    fun i => Finset.le_sup' hM.eigenvalues (Finset.mem_univ i)
  have hC2 : ∃ i₀ : Fin d, lamMax = hM.eigenvalues i₀ := by
    obtain ⟨i₀, _, hi₀⟩ :=
      Finset.exists_mem_eq_sup' (⟨⟨0, hd0⟩, Finset.mem_univ _⟩) hM.eigenvalues
    exact ⟨i₀, hi₀⟩
  have hC3 : ∀ X : Matrix (Fin d) (Fin d) ℂ,
      X ≠ 0 → 0 < (((B * X * B)ᴴ * (B * X * B)).trace).re := by
    intro X hX
    have hY_ne : B * X * B ≠ 0 := by
      intro hY0
      apply hX
      calc
        X = 1 * X * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
        _ = (A * B) * X * (B * A) := by rw [hAB, hBA]
        _ = A * (B * X * B) * A := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hY0, Matrix.mul_zero, Matrix.zero_mul]
    exact trace_conjTranspose_mul_self_re_pos hY_ne
  have hC4 : ∀ (lam : ℝ), (∀ i : Fin d, hM.eigenvalues i ≤ lam) →
      ∀ (X : Matrix (Fin d) (Fin d) ℂ),
        let Y := B * X * B;
        (((Yᴴ * Y + Y * Yᴴ) * M).trace).re ≤ 2 * lam * ((Yᴴ * Y).trace).re := by
    intro lam hlam X
    dsimp only
    set Y : Matrix (Fin d) (Fin d) ℂ := B * X * B
    set U : Matrix (Fin d) (Fin d) ℂ := (hM.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
    set Z : Matrix (Fin d) (Fin d) ℂ := Uᴴ * Y * U
    set Λ : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal (RCLike.ofReal ∘ hM.eigenvalues)
    obtain ⟨hTr_YY, hTr_M⟩ := unitary_conj_traces hM Y
    rw [hTr_YY, hTr_M, Matrix.add_mul, Matrix.trace_add, Complex.add_re,
      trace_conjTranspose_mul_self_mul_diag_re, trace_self_mul_conjTranspose_mul_diag_re]
    have hS1 : (∑ i : Fin d, (∑ j : Fin d, Complex.normSq (Z j i)) * hM.eigenvalues i) ≤
        lam * ((Zᴴ * Z).trace).re := by
      rw [trace_conjTranspose_mul_self_re, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_comm lam]
      exact mul_le_mul_of_nonneg_left (hlam i)
        (Finset.sum_nonneg fun j _ => Complex.normSq_nonneg (Z j i))
    have hS2 : (∑ i : Fin d, (∑ j : Fin d, Complex.normSq (Z i j)) * hM.eigenvalues i) ≤
        lam * ((Zᴴ * Z).trace).re := by
      rw [trace_conjTranspose_mul_self_re, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_comm lam]
      exact mul_le_mul_of_nonneg_left (hlam i)
        (Finset.sum_nonneg fun j _ => Complex.normSq_nonneg (Z i j))
    linarith
  have hC5 : ∀ (lam : ℝ) (i₀ : Fin d), lam = hM.eigenvalues i₀ →
      ∃ (X : Matrix (Fin d) (Fin d) ℂ),
        let Y := B * X * B;
        X ≠ 0 ∧
        0 < ((Yᴴ * Y).trace).re ∧
        (((Yᴴ * Y + Y * Yᴴ) * M).trace).re = 2 * lam * ((Yᴴ * Y).trace).re := by
    intro lam i₀ hlam
    set U : Matrix (Fin d) (Fin d) ℂ := (hM.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
    set Λ : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal (RCLike.ofReal ∘ hM.eigenvalues)
    have hU_mul' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hM.eigenvectorUnitary.2
    set E0 : Matrix (Fin d) (Fin d) ℂ := Matrix.stdBasisMatrix i₀ i₀ (1 : ℂ)
    set Y0 : Matrix (Fin d) (Fin d) ℂ := U * E0 * Uᴴ
    set X : Matrix (Fin d) (Fin d) ℂ := A * Y0 * A
    have hY_eq : B * X * B = Y0 := by
      calc
        B * X * B = (B * A) * Y0 * (A * B) := by simp only [X, Matrix.mul_assoc]
        _ = Y0 := by rw [hBA, hAB, Matrix.one_mul, Matrix.mul_one]
    have hZ_eq : Uᴴ * Y0 * U = E0 := by
      calc
        Uᴴ * Y0 * U = (Uᴴ * U) * E0 * (Uᴴ * U) := by simp only [Y0, Matrix.mul_assoc]
        _ = E0 := by rw [hU_mul', Matrix.one_mul, Matrix.mul_one]
    have hE0_conj : E0ᴴ = E0 := by
      dsimp only [E0]
      rw [Matrix.conjTranspose_stdBasisMatrix, star_one]
    have hE0_mul : E0 * E0 = E0 := by
      dsimp only [E0]
      rw [Matrix.StdBasisMatrix.mul_same, mul_one]
    have hE0_mul_Λ : E0 * Λ = Matrix.stdBasisMatrix i₀ i₀ (RCLike.ofReal (hM.eigenvalues i₀) : ℂ) := by
      ext a b
      simp only [E0, Λ, Matrix.mul_diagonal, Matrix.stdBasisMatrix, Matrix.of_apply,
        Function.comp_apply]
      by_cases h : i₀ = a ∧ i₀ = b
      · obtain ⟨rfl, rfl⟩ := h
        simp
      · simp [h]
    obtain ⟨hTr_YY, hTr_M⟩ := unitary_conj_traces hM Y0
    have hTr_Y0 : ((Y0ᴴ * Y0).trace).re = 1 := by
      rw [hTr_YY, hZ_eq, hE0_conj, hE0_mul]
      dsimp only [E0]
      rw [Matrix.StdBasisMatrix.trace_eq, Complex.one_re]
    have hTr_E0Λ : ((E0 * Λ).trace).re = hM.eigenvalues i₀ := by
      rw [hE0_mul_Λ, Matrix.StdBasisMatrix.trace_eq]
      exact RCLike.ofReal_re (K := ℂ) (hM.eigenvalues i₀)
    have hTr_M_Y0 : (((Y0ᴴ * Y0 + Y0 * Y0ᴴ) * M).trace).re = 2 * hM.eigenvalues i₀ := by
      rw [hTr_M, hZ_eq, hE0_conj, hE0_mul, Matrix.add_mul, Matrix.trace_add, Complex.add_re,
        hTr_E0Λ]
      ring
    refine ⟨X, ?_, ?_, ?_⟩
    · intro hX0
      have hY0_zero : Y0 = 0 := by rw [← hY_eq, hX0, Matrix.mul_zero, Matrix.zero_mul]
      rw [hY0_zero, Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.trace_zero,
        Complex.zero_re] at hTr_Y0
      norm_num at hTr_Y0
    · dsimp only
      rw [hY_eq, hTr_Y0]
      exact zero_lt_one
    · dsimp only
      rw [hY_eq, hTr_Y0, hTr_M_Y0, hlam]
      ring
  have hC6 : ∀ (lam : ℝ), (∀ i : Fin d, hM.eigenvalues i ≤ lam) →
      ∀ (X : Matrix (Fin d) (Fin d) ℂ),
        X ≠ 0 →
        X.trace = 0 →
        let Y := B * X * B;
        (((Yᴴ * Y + Y * Yᴴ) * M).trace).re / (2 * ((Yᴴ * Y).trace).re) ≤ lam := by
    intro lam hlam X hX _hXtr
    dsimp only
    have hpos : 0 < (((B * X * B)ᴴ * (B * X * B)).trace).re := hC3 X hX
    have h2pos : 0 < 2 * (((B * X * B)ᴴ * (B * X * B)).trace).re := by linarith
    have hle := hC4 lam hlam X
    rw [div_le_iff₀ h2pos]
    linarith
  have hC7 : lamMax ≤ ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) M‖ := by
    obtain ⟨i₀, hi₀⟩ := hC2
    rw [hi₀]
    set v : EuclideanSpace ℂ (Fin d) := hM.eigenvectorBasis i₀
    have hMv : Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) M v = (hM.eigenvalues i₀) • v := by
      ext k
      calc
        (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) M v) k
          = WithLp.equiv 2 (Fin d → ℂ) (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) M v) k := rfl
        _ = (M *ᵥ ⇑v) k := by
            rw [Matrix.piLp_equiv_toEuclideanCLM, Matrix.toLin'_apply]
        _ = ((hM.eigenvalues i₀) • ⇑v) k := congr_fun (hM.mulVec_eigenvectorBasis i₀) k
        _ = ((hM.eigenvalues i₀) • v) k := rfl
    have hle_op : ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) M v‖ ≤
        ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) M‖ * ‖v‖ :=
      ContinuousLinearMap.le_opNorm _ v
    have hv_norm : ‖v‖ = 1 := hM.eigenvectorBasis.orthonormal.1 i₀
    simp only [hMv, norm_smul, hv_norm, mul_one, Real.norm_eq_abs] at hle_op
    exact (le_abs_self (hM.eigenvalues i₀)).trans hle_op
  exact ⟨hC1, hC2, hC3, hC4, hC5, hC6, hC7⟩

/-! ### Part (d1): Inverse-Derivative Algebraic Identity -/

private lemma partD1_inverseDeriv : PartD1_InverseDeriv := by
  have h1 : ∀ (d : ℕ) (S R dS dR : Matrix (Fin d) (Fin d) ℂ),
      S * R = 1 →
      dS * R + S * dR = 0 →
      dR = -(R * dS * R) := by
    intro d S R dS dR hSR hderiv
    have hRS : R * S = 1 := Matrix.mul_eq_one_comm.mp hSR
    have h0 : R * dS * R + dR = 0 := by
      calc
        R * dS * R + dR = R * (dS * R) + (R * S) * dR := by
          rw [hRS, Matrix.one_mul, Matrix.mul_assoc]
        _ = R * (dS * R + S * dR) := by rw [Matrix.mul_add, Matrix.mul_assoc]
        _ = 0 := by rw [hderiv, Matrix.mul_zero]
    exact eq_neg_of_add_eq_zero_right h0
  refine ⟨h1, ?_⟩
  intro d A B dS dR hAB hBA hderiv
  have hAA_BB : (A * A) * (B * B) = 1 := by
    calc
      (A * A) * (B * B) = A * (A * B) * B := by simp only [Matrix.mul_assoc]
      _ = A * 1 * B := by rw [hAB]
      _ = A * B := by rw [Matrix.mul_one]
      _ = 1 := hAB
  have hdR : dR = -((B * B) * dS * (B * B)) := h1 d (A * A) (B * B) dS dR hAA_BB hderiv
  refine ⟨hdR, ?_⟩
  calc
    A * dR * A = A * -((B * B) * dS * (B * B)) * A := by rw [hdR]
    _ = -((A * B) * B * dS * B * (B * A)) := by
      simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    _ = -(B * dS * B) := by rw [hAB, hBA, Matrix.one_mul, Matrix.mul_one]

/-! ### Part (d2): Gibbs Duhamel Shift and Commuting Gibbs Reduction -/

private lemma partD2_gibbsReduction : PartD2_GibbsReduction := by
  constructor
  · intro d E dK avg hE_cont hE_add hE_zero
    have hE_mid : E (-1 / 4) * E (1 / 2) * E (-1 / 4) = 1 := by
      rw [← hE_add, ← hE_add]
      have h0 : (-1 / 4 : ℝ) + 1 / 2 + -1 / 4 = 0 := by norm_num
      rw [h0, hE_zero]
    have hE_rev_cont : ∀ i j : Fin d, Continuous (fun u : ℝ => E (1 / 2 - u) i j) :=
      fun i j => (hE_cont i j).comp (continuous_const.sub continuous_id)
    have hE_neg_cont : ∀ i j : Fin d, Continuous (fun τ : ℝ => E (-τ) i j) :=
      fun i j => (hE_cont i j).comp continuous_neg
    have hf_cont : ∀ i j : Fin d, Continuous (fun u : ℝ => (E u * dK * E (1 / 2 - u)) i j) :=
      continuous_mat_mul (continuous_mat_mul hE_cont fun _ _ => continuous_const) hE_rev_cont
    have hPf_cont : ∀ i j : Fin d,
        Continuous (fun u : ℝ => (E (-1 / 4) * (E u * dK * E (1 / 2 - u))) i j) :=
      continuous_mat_mul (fun _ _ => continuous_const) hf_cont
    have hterm1 :
        E (-1 / 4) * (-(((1 / 2 : ℂ) * avg) • E (1 / 2))) * E (-1 / 4) =
          matIntervalIntegral (fun _ => -(avg • (1 : Matrix (Fin d) (Fin d) ℂ))) (-1 / 4) (1 / 4) := by
      calc
        E (-1 / 4) * (-(((1 / 2 : ℂ) * avg) • E (1 / 2))) * E (-1 / 4)
          = -(((1 / 2 : ℂ) * avg) • (E (-1 / 4) * E (1 / 2) * E (-1 / 4))) := by
              rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul]
        _ = -(((1 / 2 : ℂ) * avg) • (1 : Matrix (Fin d) (Fin d) ℂ)) := by rw [hE_mid]
        _ = matIntervalIntegral
              (fun _ => -(avg • (1 : Matrix (Fin d) (Fin d) ℂ))) (-1 / 4) (1 / 4) := by
              ext i j
              simp only [matIntervalIntegral, Matrix.of_apply, intervalIntegral.integral_const,
                Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
              have hhalf : (1 / 4 : ℝ) - (-1 / 4 : ℝ) = 1 / 2 := by norm_num
              rw [hhalf, Complex.real_smul]
              push_cast
              ring
    have hterm2 :
        E (-1 / 4) * matIntervalIntegral (fun u => E u * dK * E (1 / 2 - u)) 0 (1 / 2) *
            E (-1 / 4) =
          matIntervalIntegral (fun τ => E τ * dK * E (-τ)) (-1 / 4) (1 / 4) := by
      rw [mul_matIntervalIntegral _ _ _ _ hf_cont, matIntervalIntegral_mul _ _ _ _ hPf_cont]
      ext i j
      simp only [matIntervalIntegral, Matrix.of_apply]
      have hshift : ∀ u : ℝ,
          (E (-1 / 4) * (E u * dK * E (1 / 2 - u)) * E (-1 / 4)) i j =
            (E (u - 1 / 4) * dK * E (-(u - 1 / 4))) i j := by
        intro u
        have hmat : E (-1 / 4) * (E u * dK * E (1 / 2 - u)) * E (-1 / 4) =
            E (u - 1 / 4) * dK * E (-(u - 1 / 4)) := by
          calc
            E (-1 / 4) * (E u * dK * E (1 / 2 - u)) * E (-1 / 4)
              = (E (-1 / 4) * E u) * dK * (E (1 / 2 - u) * E (-1 / 4)) := by
                  simp only [Matrix.mul_assoc]
            _ = E (-1 / 4 + u) * dK * E ((1 / 2 - u) + -1 / 4) := by rw [← hE_add, ← hE_add]
            _ = E (u - 1 / 4) * dK * E (-(u - 1 / 4)) := by
                  have ha : (-1 / 4 : ℝ) + u = u - 1 / 4 := by ring
                  have hb : (1 / 2 - u) + (-1 / 4 : ℝ) = -(u - 1 / 4) := by ring
                  rw [ha, hb]
        rw [hmat]
      simp_rw [hshift]
      rw [intervalIntegral.integral_comp_sub_right
        (fun τ : ℝ => (E τ * dK * E (-τ)) i j) (1 / 4 : ℝ)]
      have ha : (0 : ℝ) - 1 / 4 = -1 / 4 := by norm_num
      have hb : (1 / 2 : ℝ) - 1 / 4 = 1 / 4 := by norm_num
      rw [ha, hb]
    have hg_cont : ∀ i j : Fin d, Continuous (fun τ : ℝ => (E τ * dK * E (-τ)) i j) :=
      continuous_mat_mul (continuous_mat_mul hE_cont fun _ _ => continuous_const) hE_neg_cont
    have hintegrand : ∀ τ : ℝ,
        -(avg • (1 : Matrix (Fin d) (Fin d) ℂ)) + E τ * dK * E (-τ) =
          E τ * (dK - avg • (1 : Matrix (Fin d) (Fin d) ℂ)) * E (-τ) := by
      intro τ
      have hcancel : E τ * E (-τ) = 1 := by
        rw [← hE_add]
        have h0 : τ + -τ = 0 := by ring
        rw [h0, hE_zero]
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
        hcancel, sub_eq_add_neg, add_comm]
    calc
      E (-1 / 4) *
          (-(((1 / 2 : ℂ) * avg) • E (1 / 2)) +
            matIntervalIntegral (fun u => E u * dK * E (1 / 2 - u)) 0 (1 / 2)) *
          E (-1 / 4)
        = E (-1 / 4) * (-(((1 / 2 : ℂ) * avg) • E (1 / 2))) * E (-1 / 4) +
            E (-1 / 4) * matIntervalIntegral (fun u => E u * dK * E (1 / 2 - u)) 0 (1 / 2) *
              E (-1 / 4) := by
            rw [Matrix.mul_add, Matrix.add_mul]
      _ = matIntervalIntegral (fun _ => -(avg • (1 : Matrix (Fin d) (Fin d) ℂ))) (-1 / 4) (1 / 4) +
            matIntervalIntegral (fun τ => E τ * dK * E (-τ)) (-1 / 4) (1 / 4) := by
            rw [hterm1, hterm2]
      _ = matIntervalIntegral
            (fun τ => -(avg • (1 : Matrix (Fin d) (Fin d) ℂ)) + E τ * dK * E (-τ))
            (-1 / 4) (1 / 4) :=
            matIntervalIntegral_add _ _ _ _ (fun _ _ => continuous_const) hg_cont
      _ = matIntervalIntegral
            (fun τ => E τ * (dK - avg • (1 : Matrix (Fin d) (Fin d) ℂ)) * E (-τ))
            (-1 / 4) (1 / 4) := by
            simp_rw [hintegrand]
  · intro d rhoPow C hinv hcomm
    ext i j
    simp only [matIntervalIntegral, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    have hcongr : ∫ τ in (-1 / 4 : ℝ)..(1 / 4 : ℝ), (rhoPow (-τ) * C * rhoPow τ) i j =
        ∫ _ in (-1 / 4 : ℝ)..(1 / 4 : ℝ), C i j := by
      refine intervalIntegral.integral_congr fun τ hτ => ?_
      rw [Set.uIcc_of_le (by norm_num : (-1 / 4 : ℝ) ≤ 1 / 4)] at hτ
      have hmat : rhoPow (-τ) * C * rhoPow τ = C := by
        rw [hcomm τ hτ, Matrix.mul_assoc, hinv τ hτ, Matrix.mul_one]
      rw [hmat]
    rw [hcongr, intervalIntegral.integral_const]
    have hhalf : (1 / 4 : ℝ) - (-1 / 4 : ℝ) = 1 / 2 := by norm_num
    rw [hhalf, Complex.real_smul]
    push_cast
    rfl

/-! ### Main Target Theorem -/

/-- Complete proof of all four claims (a)–(d) of Lemma `lem:exact-hs`. -/
theorem target_theorem : TargetProp :=
  ⟨partA_hermitian, partB_traceIdentity, partC_spectralBound,
    partD1_inverseDeriv, partD2_gibbsReduction⟩

/-! ### Non-Vacuity Witness (`hypotheses_satisfiable`) -/

private lemma fin2_cases {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i : Fin 2, P i := by
  rintro ⟨_ | _ | n, hn⟩
  · exact h0
  · exact h1
  · omega

/-- Concrete non-commuting `d = 2` witness proving that all hypotheses in `Spec.lean` are
    jointly satisfiable by a genuinely non-degenerate quantum system. -/
theorem hypotheses_satisfiable : WitnessProp := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(2 : ℂ), 1]
  let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 / 2 : ℂ), 1]
  let D : Matrix (Fin 2) (Fin 2) ℂ := !![(0 : ℂ), 1; 1, 0]
  let X : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), -1]
  let dS : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(16 : ℂ), 0]
  let dR : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(-1 : ℂ), 0]
  let C : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), 0]
  let E : ℝ → Matrix (Fin 2) (Fin 2) ℂ :=
    fun t => Matrix.diagonal ![((Real.exp t : ℝ) : ℂ), 1]
  have h01 : (0 : Fin 2) ≠ 1 := by
    intro h
    have hv := congr_arg Fin.val h
    norm_num at hv
  have h10 : (1 : Fin 2) ≠ 0 := h01.symm
  have hA : A.IsHermitian := by
    dsimp only [A]
    rw [Matrix.isHermitian_diagonal_iff]
    refine fin2_cases ?_ ?_ <;> simp [IsSelfAdjoint]
  have hB : B.IsHermitian := by
    dsimp only [B]
    rw [Matrix.isHermitian_diagonal_iff]
    refine fin2_cases ?_ ?_ <;> simp [IsSelfAdjoint]
  have hD : D.IsHermitian := by
    refine Matrix.IsHermitian.ext (fin2_cases ?_ ?_)
    · exact fin2_cases (by simp [D]) (by simp [D])
    · exact fin2_cases (by simp [D]) (by simp [D])
  have hAB : A * B = 1 := by
    dsimp only [A, B]
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one, Matrix.diagonal_eq_diagonal_iff]
    refine fin2_cases ?_ ?_
    · simp only [Matrix.cons_val_zero, Pi.one_apply]; norm_num
    · simp only [Matrix.cons_val_one, Matrix.head_cons, Pi.one_apply, mul_one]
  have hBA : B * A = 1 := by
    dsimp only [A, B]
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one, Matrix.diagonal_eq_diagonal_iff]
    refine fin2_cases ?_ ?_
    · simp only [Matrix.cons_val_zero, Pi.one_apply]; norm_num
    · simp only [Matrix.cons_val_one, Matrix.head_cons, Pi.one_apply, mul_one]
  have hAD_ne : A * D ≠ D * A := by
    intro h
    have hentry := congr_fun (congr_fun h 0) 1
    simp only [A, D, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, mul_one, one_mul] at hentry
    norm_num at hentry
  have hX_ne : X ≠ 0 := by
    intro h
    have h00 := congr_fun (congr_fun h 0) 0
    simp only [X, Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Matrix.zero_apply] at h00
    exact one_ne_zero h00
  have hX_tr : X.trace = 0 := by
    dsimp only [X]
    rw [Matrix.trace_diagonal, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    ring
  have hdS_ne : dS ≠ 0 := by
    intro h
    have h00 := congr_fun (congr_fun h 0) 0
    simp only [dS, Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Matrix.zero_apply] at h00
    norm_num at h00
  have hdR_ne : dR ≠ 0 := by
    intro h
    have h00 := congr_fun (congr_fun h 0) 0
    simp only [dR, Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Matrix.zero_apply] at h00
    norm_num at h00
  have hdSdR : dS * (B * B) + (A * A) * dR = 0 := by
    dsimp only [dS, dR, A, B]
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_add, ← Matrix.diagonal_zero, Matrix.diagonal_eq_diagonal_iff]
    refine fin2_cases ?_ ?_
    · simp only [Matrix.cons_val_zero]; norm_num
    · simp only [Matrix.cons_val_one, Matrix.head_cons]; norm_num
  have hE_cont : ∀ i j : Fin 2, Continuous (fun t : ℝ => E t i j) := by
    refine fin2_cases (fin2_cases ?_ ?_) (fin2_cases ?_ ?_)
    · simpa only [E, Matrix.diagonal_apply_eq, Matrix.cons_val_zero] using
        Complex.continuous_ofReal.comp Real.continuous_exp
    · simpa only [E, Matrix.diagonal_apply_ne _ h01] using
        (continuous_const : Continuous fun _ : ℝ => (0 : ℂ))
    · simpa only [E, Matrix.diagonal_apply_ne _ h10] using
        (continuous_const : Continuous fun _ : ℝ => (0 : ℂ))
    · simpa only [E, Matrix.diagonal_apply_eq, Matrix.cons_val_one, Matrix.head_cons] using
        (continuous_const : Continuous fun _ : ℝ => (1 : ℂ))
  have hE_add : ∀ a b : ℝ, E (a + b) = E a * E b := by
    intro a b
    dsimp only [E]
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_eq_diagonal_iff]
    refine fin2_cases ?_ ?_
    · simp only [Matrix.cons_val_zero, Real.exp_add, Complex.ofReal_mul]
    · simp only [Matrix.cons_val_one, Matrix.head_cons, mul_one]
  have hE_zero : E 0 = 1 := by
    dsimp only [E]
    rw [← Matrix.diagonal_one, Matrix.diagonal_eq_diagonal_iff]
    refine fin2_cases ?_ ?_
    · simp only [Matrix.cons_val_zero, Pi.one_apply, Real.exp_zero, Complex.ofReal_one]
    · simp only [Matrix.cons_val_one, Matrix.head_cons, Pi.one_apply]
  have hE_one_ne : E 1 ≠ 1 := by
    intro h
    have h00 := congr_fun (congr_fun h 0) 0
    simp only [E, Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Matrix.one_apply_eq] at h00
    have hreal : Real.exp 1 = 1 := Complex.ofReal_injective (by simpa using h00)
    have hlt : (1 : ℝ) < Real.exp 1 := by
      have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
      linarith
    linarith
  have hC_ne : C ≠ 0 := by
    intro h
    have h00 := congr_fun (congr_fun h 0) 0
    simp only [C, Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Matrix.zero_apply] at h00
    exact one_ne_zero h00
  have hE_inv : ∀ τ ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4), E (-τ) * E τ = 1 := by
    intro τ _
    rw [← hE_add]
    have h0 : -τ + τ = 0 := by ring
    rw [h0, hE_zero]
  have hE_comm : ∀ τ ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4), E (-τ) * C = C * E (-τ) := by
    intro τ _
    dsimp only [E, C]
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_eq_diagonal_iff]
    intro i
    exact mul_comm _ _
  exact ⟨A, B, D, X, dS, dR, C, E,
    hA, hB, hD, hAB, hBA, hAD_ne, hX_ne, hX_tr, hdS_ne, hdR_ne, hdSdR,
    hE_cont, hE_add, hE_zero, hE_one_ne, hC_ne, hE_inv, hE_comm⟩

end QIMP.ExactHs
