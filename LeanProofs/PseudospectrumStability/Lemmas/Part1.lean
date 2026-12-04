import LeanProofs.PseudospectrumStability.Spec
import Mathlib.Analysis.NormedSpace.HahnBanach.Extension
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Part 1: Exact Distance to Singularity (`Part1_DistanceToSingularity`)

Proves:
1. For `2 ≤ d`, `tracelessSubspace d` and `tracelessHermitian d` are `Nontrivial`.
2. For any finite-dimensional nontrivial normed space `V` over `𝕜` (`[RCLike 𝕜]`) and
   `A : V ≃L[𝕜] V`, the pseudospectral threshold at `0` equals `‖A⁻¹‖⁻¹` and is the
   exact attained minimum (`IsLeast`) of `{‖Δ‖ : 0 ∈ σ(A + Δ)}`.
-/

open scoped ComplexOrder Matrix

noncomputable section

namespace QIMP.PseudospectrumStability

/-- Explicit nonzero traceless Hermitian matrix for `2 ≤ d`: `diag(1, -1, 0, ..., 0)`. -/
def tracelessWitnessMat (d : ℕ) : Mat d :=
  Matrix.diagonal (fun i : Fin d => if i.val = 0 then (1 : ℂ) else if i.val = 1 then (-1 : ℂ) else 0)

theorem tracelessWitnessMat_trace {d : ℕ} (hd : 2 ≤ d) :
    (tracelessWitnessMat d).trace = 0 := by
  classical
  simp only [tracelessWitnessMat, Matrix.trace_diagonal]
  have h0 : (⟨0, by omega⟩ : Fin d) ∈ Finset.univ := Finset.mem_univ _
  have h1 : (⟨1, by omega⟩ : Fin d) ∈ (Finset.univ : Finset (Fin d)).erase ⟨0, by omega⟩ := by
    simp [Fin.ext_iff]
  rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ h1]
  have hrest :
      ∑ x ∈ ((Finset.univ : Finset (Fin d)).erase ⟨0, by omega⟩).erase ⟨1, by omega⟩,
        (if x.val = 0 then (1 : ℂ) else if x.val = 1 then (-1 : ℂ) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    simp only [Finset.mem_erase] at hx
    have hx0 : x.val ≠ 0 := fun h => hx.2.1 (Fin.ext h)
    have hx1 : x.val ≠ 1 := fun h => hx.1 (Fin.ext h)
    simp [hx0, hx1]
  simp [hrest]

theorem tracelessWitnessMat_isHermitian (d : ℕ) :
    (tracelessWitnessMat d).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, tracelessWitnessMat, Matrix.diagonal_apply]
  by_cases hij : j = i
  · subst hij
    split_ifs <;> simp
  · have hji : i ≠ j := Ne.symm hij
    simp [hij, hji]

theorem tracelessWitnessMat_ne_zero {d : ℕ} (hd : 2 ≤ d) :
    tracelessWitnessMat d ≠ 0 := by
  intro h
  have h00 := congr_fun (congr_fun h ⟨0, by omega⟩) ⟨0, by omega⟩
  simp [tracelessWitnessMat] at h00

theorem tracelessSubspace_nontrivial {d : ℕ} (hd : 2 ≤ d) :
    Nontrivial (tracelessSubspace d) := by
  refine ⟨⟨⟨tracelessWitnessMat d, tracelessWitnessMat_trace hd⟩, 0, ?_⟩⟩
  intro h
  exact tracelessWitnessMat_ne_zero hd (congrArg Subtype.val h)

theorem tracelessHermitian_nontrivial {d : ℕ} (hd : 2 ≤ d) :
    Nontrivial (tracelessHermitian d) := by
  refine ⟨⟨⟨tracelessWitnessMat d,
    ⟨tracelessWitnessMat_trace hd, tracelessWitnessMat_isHermitian d⟩⟩, 0, ?_⟩⟩
  intro h
  exact tracelessWitnessMat_ne_zero hd (congrArg Subtype.val h)

/-- Helper: for `A : V ≃L[𝕜] V` on a nontrivial normed space, `0 < ‖A.symm.toContinuousLinearMap‖`. -/
theorem norm_symm_pos {𝕜 : Type*} [RCLike 𝕜] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] [Nontrivial V] (A : V ≃L[𝕜] V) :
    0 < ‖A.symm.toContinuousLinearMap‖ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hle : ‖v‖ ≤ ‖A.symm.toContinuousLinearMap‖ * ‖A v‖ := by
    calc ‖v‖ = ‖A.symm (A v)‖ := by simp
      _ ≤ ‖A.symm.toContinuousLinearMap‖ * ‖A v‖ := A.symm.toContinuousLinearMap.le_opNorm (A v)
  by_contra h
  push_neg at h
  have h0 : ‖A.symm.toContinuousLinearMap‖ = 0 := le_antisymm h (norm_nonneg _)
  rw [h0, zero_mul] at hle
  linarith

/-- Helper: `-A` as a `ContinuousLinearEquiv`. -/
def negCLE {𝕜 : Type*} [RCLike 𝕜] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] (A : V ≃L[𝕜] V) : V ≃L[𝕜] V :=
  A.trans (ContinuousLinearEquiv.neg 𝕜)

lemma negCLE_toCLM {𝕜 : Type*} [RCLike 𝕜] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] (A : V ≃L[𝕜] V) :
    (negCLE A).toContinuousLinearMap = -A.toContinuousLinearMap := by
  ext v
  simp [negCLE]

lemma negCLE_symm_toCLM {𝕜 : Type*} [RCLike 𝕜] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] (A : V ≃L[𝕜] V) :
    (negCLE A).symm.toContinuousLinearMap = -A.symm.toContinuousLinearMap := by
  ext v
  simp [negCLE]

/-- **Proposition `prop:ps-stability`, Item 1**: exact distance to singularity. -/
theorem part1_distance_to_singularity : Part1_DistanceToSingularity := by
  refine ⟨fun d hd => ⟨tracelessSubspace_nontrivial hd, tracelessHermitian_nontrivial hd⟩, ?_⟩
  intro 𝕜 _ V _ _ _ _ A
  dsimp only
  set ε₀ : ℝ := ‖A.symm.toContinuousLinearMap‖⁻¹
  have hAsymm_pos : 0 < ‖A.symm.toContinuousLinearMap‖ := norm_symm_pos A
  have hε₀_pos : 0 < ε₀ := inv_pos.mpr hAsymm_pos
  -- Step 1: Characterize S_ps = Set.Ioi ε₀
  have hS_ps_eq :
      {ε : ℝ | 0 < ε ∧ (0 : 𝕜) ∈ reducedPseudospectrum A.toContinuousLinearMap ε} = Set.Ioi ε₀ := by
    ext ε
    simp only [Set.mem_setOf_eq, Set.mem_Ioi, reducedPseudospectrum, zero_smul, zero_sub]
    constructor
    · rintro ⟨hε_pos, hnot | ⟨R, hR, hlt⟩⟩
      · exfalso
        exact hnot ⟨negCLE A, negCLE_toCLM A⟩
      · have hRsymm : R.symm.toContinuousLinearMap = -A.symm.toContinuousLinearMap := by
          ext v
          have h1 : R (-(A.symm v)) = v := by
            have := congrArg (fun f => f (-(A.symm v))) hR
            simpa using this
          simpa using congrArg R.symm h1 |>.symm
        rw [hRsymm, norm_neg] at hlt
        calc ε₀ = ‖A.symm.toContinuousLinearMap‖⁻¹ := rfl
          _ < (ε⁻¹)⁻¹ := inv_strictAnti₀ (inv_pos.mpr hε_pos) hlt
          _ = ε := inv_inv ε
    · intro hlt
      have hε_pos : 0 < ε := lt_trans hε₀_pos hlt
      refine ⟨hε_pos, Or.inr ⟨negCLE A, negCLE_toCLM A, ?_⟩⟩
      rw [negCLE_symm_toCLM, norm_neg]
      calc ε⁻¹ < ε₀⁻¹ := inv_strictAnti₀ hε₀_pos hlt
        _ = ‖A.symm.toContinuousLinearMap‖ := inv_inv _
  -- Step 2: Lower bound on S_sing
  have hSing_lb : ∀ r ∈ {r : ℝ | ∃ Δ : V →L[𝕜] V,
      (∃ v : V, v ≠ 0 ∧ (A.toContinuousLinearMap + Δ) v = 0) ∧ ‖Δ‖ = r}, ε₀ ≤ r := by
    rintro r ⟨Δ, ⟨v, hv, hAv⟩, rfl⟩
    have hAv' : A v = -(Δ v) := by
      have : A v + Δ v = 0 := by simpa using hAv
      exact eq_neg_of_add_eq_zero_left this
    have hv_eq : v = -(A.symm (Δ v)) := by
      have := congrArg A.symm hAv'
      simpa using this
    have hnorm : ‖v‖ ≤ ‖A.symm.toContinuousLinearMap‖ * ‖Δ‖ * ‖v‖ := by
      calc ‖v‖ = ‖-(A.symm (Δ v))‖ := congrArg norm hv_eq
        _ = ‖A.symm (Δ v)‖ := norm_neg _
        _ ≤ ‖A.symm.toContinuousLinearMap‖ * ‖Δ v‖ := A.symm.toContinuousLinearMap.le_opNorm _
        _ ≤ ‖A.symm.toContinuousLinearMap‖ * (‖Δ‖ * ‖v‖) := by
          gcongr
          exact Δ.le_opNorm v
        _ = ‖A.symm.toContinuousLinearMap‖ * ‖Δ‖ * ‖v‖ := by ring
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have h1 : 1 ≤ ‖A.symm.toContinuousLinearMap‖ * ‖Δ‖ := by
      nlinarith
    calc ε₀ = ‖A.symm.toContinuousLinearMap‖⁻¹ := rfl
      _ = ‖A.symm.toContinuousLinearMap‖⁻¹ * 1 := (mul_one _).symm
      _ ≤ ‖A.symm.toContinuousLinearMap‖⁻¹ * (‖A.symm.toContinuousLinearMap‖ * ‖Δ‖) := by
        gcongr
      _ = ‖Δ‖ := by field_simp [ne_of_gt hAsymm_pos]
  -- Step 3: Attainment of ε₀ in S_sing via compactness of the unit sphere + Hahn-Banach
  have hSing_mem : ε₀ ∈ {r : ℝ | ∃ Δ : V →L[𝕜] V,
      (∃ v : V, v ≠ 0 ∧ (A.toContinuousLinearMap + Δ) v = 0) ∧ ‖Δ‖ = r} := by
    haveI : ProperSpace V := FiniteDimensional.proper 𝕜 V
    have hcomp : IsCompact (Metric.sphere (0 : V) 1) := isCompact_sphere (0 : V) 1
    have hne : (Metric.sphere (0 : V) 1).Nonempty := by
      obtain ⟨x, hx⟩ := exists_ne (0 : V)
      refine ⟨((‖x‖⁻¹ : ℝ) : 𝕜) • x, ?_⟩
      simp [Metric.mem_sphere, norm_smul, abs_of_pos (norm_pos_iff.mpr hx),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
    have hcont : ContinuousOn (fun u : V => ‖A.symm u‖) (Metric.sphere (0 : V) 1) :=
      (continuous_norm.comp A.symm.continuous).continuousOn
    obtain ⟨u₀, hu₀_mem, hu₀_max⟩ := hcomp.exists_isMaxOn hne hcont
    have hu₀_norm : ‖u₀‖ = 1 := by simpa [Metric.mem_sphere] using hu₀_mem
    -- Show ‖A.symm u₀‖ = ‖A.symm.toContinuousLinearMap‖
    have hu₀_att : ‖A.symm u₀‖ = ‖A.symm.toContinuousLinearMap‖ := by
      apply le_antisymm
      · simpa [hu₀_norm] using A.symm.toContinuousLinearMap.le_opNorm u₀
      · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
        intro x
        by_cases hx : x = 0
        · simp [hx]
        · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
          set u : V := ((‖x‖⁻¹ : ℝ) : 𝕜) • x
          have hu_mem : u ∈ Metric.sphere (0 : V) 1 := by
            simp [u, Metric.mem_sphere, norm_smul, abs_of_pos hx_pos,
              inv_mul_cancel₀ (ne_of_gt hx_pos)]
          have hle : ‖A.symm u‖ ≤ ‖A.symm u₀‖ := hu₀_max hu_mem
          have hscale : ‖A.symm u‖ = ‖x‖⁻¹ * ‖A.symm x‖ := by
            simp [u, map_smul, norm_smul, abs_of_pos hx_pos]
          rw [hscale] at hle
          calc ‖A.symm x‖ = ‖x‖ * (‖x‖⁻¹ * ‖A.symm x‖) := by
                field_simp [ne_of_gt hx_pos]
            _ ≤ ‖x‖ * ‖A.symm u₀‖ := by gcongr
            _ = ‖A.symm u₀‖ * ‖x‖ := mul_comm _ _
    set v₀ : V := A.symm u₀
    have hv₀_norm : ‖v₀‖ = ‖A.symm.toContinuousLinearMap‖ := hu₀_att
    have hv₀_ne : v₀ ≠ 0 := by
      intro h
      rw [h, norm_zero] at hv₀_norm
      linarith
    -- Hahn-Banach dual vector for v₀
    obtain ⟨f, hf_norm, hf_val⟩ := exists_dual_vector 𝕜 v₀ hv₀_ne
    -- Rank-one singularizing perturbation Δ x = -(‖v₀‖⁻¹) • (f x) • u₀
    set Δ : V →L[𝕜] V := f.smulRight ((-(‖v₀‖⁻¹ : ℝ) : 𝕜) • u₀)
    have hΔ_sing : (A.toContinuousLinearMap + Δ) v₀ = 0 := by
      change A v₀ + Δ v₀ = 0
      simp only [Δ, ContinuousLinearMap.smulRight_apply]
      have hAv₀ : A v₀ = u₀ := A.apply_symm_apply u₀
      rw [hAv₀, hf_val, smul_smul]
      have hcoeff : (‖v₀‖ : 𝕜) * (-(‖v₀‖⁻¹ : ℝ) : 𝕜) = -1 := by
        have hpos : (‖v₀‖ : ℝ) ≠ 0 := norm_ne_zero_iff.mpr hv₀_ne
        have hpos' : (‖v₀‖ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hpos
        push_cast
        rw [mul_neg, mul_inv_cancel₀ hpos']
      rw [hcoeff, neg_one_smul, add_neg_cancel]
    have hΔ_le : ‖Δ‖ ≤ ε₀ := by
      apply ContinuousLinearMap.opNorm_le_bound _ (le_of_lt hε₀_pos)
      intro x
      simp only [Δ, ContinuousLinearMap.smulRight_apply, norm_smul, hu₀_norm, mul_one]
      have hfx : ‖f x‖ ≤ ‖x‖ := by
        simpa [hf_norm] using f.le_opNorm x
      have hsc : ‖(-(‖v₀‖⁻¹ : ℝ) : 𝕜)‖ = ε₀ := by
        rw [norm_neg, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hv₀_ne)),
          hv₀_norm]
      rw [hsc]
      calc ‖f x‖ * ε₀ ≤ ‖x‖ * ε₀ := by gcongr
        _ = ε₀ * ‖x‖ := mul_comm _ _
    have hΔ_ge : ε₀ ≤ ‖Δ‖ := hSing_lb ‖Δ‖ ⟨Δ, ⟨v₀, hv₀_ne, hΔ_sing⟩, rfl⟩
    exact ⟨Δ, ⟨v₀, hv₀_ne, hΔ_sing⟩, le_antisymm hΔ_le hΔ_ge⟩
  -- Assemble all five conjuncts
  refine ⟨hε₀_pos, ?_, ?_, ?_, ⟨hSing_mem, hSing_lb⟩⟩
  · rw [hS_ps_eq]
    exact ⟨ε₀ + 1, show ε₀ < ε₀ + 1 by linarith⟩
  · rw [hS_ps_eq]
    exact ⟨ε₀, fun _ hx => le_of_lt hx⟩
  · rw [hS_ps_eq]
    exact csInf_Ioi

end QIMP.PseudospectrumStability

end
