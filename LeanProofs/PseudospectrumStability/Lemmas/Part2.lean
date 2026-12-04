import LeanProofs.PseudospectrumStability.Spec
import LeanProofs.PseudospectrumStability.Lemmas.Part1
import LeanProofs.PseudospectrumStability.Lemmas.TraceNorm
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Part 2: Non-Perturbative Stability Ball (`Part2_StabilityBall`)

Proves the repaired Item 2 of Proposition `prop:ps-stability` via Neumann series inversion
(`Units.oneSub`) on the finite-dimensional normed space `(V, e : 𝒯₀ ≃ₗ[ℂ] V)`.
-/

open scoped ComplexOrder Matrix

noncomputable section

namespace QIMP.PseudospectrumStability

/-- Norm bound for the Neumann inverse `(1 + M)⁻¹` in `V →L[ℂ] V` when `‖M‖ < 1`. -/
lemma norm_oneAdd_inv_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [CompleteSpace V] (M : V →L[ℂ] V) (hM : ‖M‖ < 1) :
    let U : (V →L[ℂ] V)ˣ := Units.oneSub (-M) (by simpa using hM)
    ‖(↑U⁻¹ : V →L[ℂ] V)‖ ≤ (1 - ‖M‖)⁻¹ := by
  intro U
  have h1 : ‖(1 : V →L[ℂ] V)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have htsum : ‖∑' n : ℕ, (-M) ^ n‖ ≤ ‖(1 : V →L[ℂ] V)‖ - 1 + (1 - ‖-M‖)⁻¹ :=
    tsum_geometric_le_of_norm_lt_one (-M) (by simpa using hM)
  rw [norm_neg] at htsum
  change ‖∑' n : ℕ, (-M) ^ n‖ ≤ (1 - ‖M‖)⁻¹
  linarith

/-- Helper evaluating `transportEquiv` on `e y`. -/
lemma transportEquiv_apply {d : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (e : tracelessSubspace d ≃ₗ[ℂ] V) (A : tracelessSubspace d ≃ₗ[ℂ] tracelessSubspace d)
    (y : tracelessSubspace d) :
    transportEquiv e A (e y) = e (A y) := by
  simp [transportEquiv]

/-- Helper evaluating `(transportEquiv e A).symm` on `e y`. -/
lemma transportEquiv_symm_apply {d : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (e : tracelessSubspace d ≃ₗ[ℂ] V) (A : tracelessSubspace d ≃ₗ[ℂ] tracelessSubspace d)
    (y : tracelessSubspace d) :
    (transportEquiv e A).symm (e y) = e (A.symm y) := by
  simp [transportEquiv]

/-- Helper evaluating `transportEndo` on `e y`. -/
lemma transportEndo_apply {d : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (e : tracelessSubspace d ≃ₗ[ℂ] V) (T : tracelessSubspace d →ₗ[ℂ] tracelessSubspace d)
    (y : tracelessSubspace d) :
    transportEndo e T (e y) = e (T y) := by
  simp [transportEndo]

/-- **Proposition `prop:ps-stability`, Item 2**: non-perturbative stability ball. -/
theorem part2_stability_ball : Part2_StabilityBall := by
  intro d hd PL V _ _ e E hE
  dsimp only
  intro hE_lt
  letI : FiniteDimensional ℂ V := Module.Finite.equiv e
  letI : CompleteSpace V := FiniteDimensional.complete ℂ V
  letI : Nontrivial (tracelessSubspace d) := tracelessSubspace_nontrivial hd
  letI : Nontrivial V := e.injective.nontrivial
  set A_V : V ≃L[ℂ] V := transportEquiv e PL.restricted
  set ε₀ : ℝ := ‖A_V.symm.toContinuousLinearMap‖⁻¹
  set E_V : V →L[ℂ] V := transportEndo e (restrictTraceless E hE)
  set M : V →L[ℂ] V := A_V.symm.toContinuousLinearMap.comp E_V
  have hAsymm_pos : 0 < ‖A_V.symm.toContinuousLinearMap‖ := norm_symm_pos A_V
  have hε₀_pos : 0 < ε₀ := inv_pos.mpr hAsymm_pos
  have hM_lt : ‖M‖ < 1 := by
    calc ‖M‖ ≤ ‖A_V.symm.toContinuousLinearMap‖ * ‖E_V‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ < ‖A_V.symm.toContinuousLinearMap‖ * ε₀ := by
          gcongr
      _ = 1 := mul_inv_cancel₀ (ne_of_gt hAsymm_pos)
  set U : (V →L[ℂ] V)ˣ := Units.oneSub (-M) (by simpa using hM_lt)
  have hU_val : (U : V →L[ℂ] V) = 1 + M := by
    simp [U, sub_neg_eq_add]
  have hUinv_norm : ‖(↑U⁻¹ : V →L[ℂ] V)‖ ≤ (1 - ‖M‖)⁻¹ := norm_oneAdd_inv_le M hM_lt
  set b : V := e ⟨E PL.ρ_s, hE PL.ρ_s⟩
  have hDrazin_eq :
      A_V.symm b = e ⟨PL.drazinMap (E PL.ρ_s), PL.drazinMap_trace_zero (E PL.ρ_s)⟩ := by
    have hsub : E PL.ρ_s - (E PL.ρ_s).trace • PL.ρ_s = E PL.ρ_s := by
      simp [hE PL.ρ_s]
    have h1 : PL.restricted.symm ⟨E PL.ρ_s, hE PL.ρ_s⟩ =
        ⟨PL.drazinMap (E PL.ρ_s), PL.drazinMap_trace_zero (E PL.ρ_s)⟩ := by
      apply Subtype.ext
      simp only [PrimitiveLindbladian.drazinMap, LinearMap.coe_mk, AddHom.coe_mk]
      congr 2
      exact Subtype.ext hsub.symm
    calc A_V.symm b = e (PL.restricted.symm ⟨E PL.ρ_s, hE PL.ρ_s⟩) :=
          transportEquiv_symm_apply e PL.restricted _
      _ = e ⟨PL.drazinMap (E PL.ρ_s), PL.drazinMap_trace_zero (E PL.ρ_s)⟩ := by rw [h1]
  -- Equivalence characterizing stationary trace-1 operators via U
  have hchar : ∀ (ρ : Mat d) (hρ_tr : ρ.trace = 1),
      (PL.L + E) ρ = 0 ↔
        e ⟨ρ - PL.ρ_s, by
          change (ρ - PL.ρ_s).trace = 0
          simp [Matrix.trace_sub, hρ_tr, PL.isDensity.2]⟩ =
        -((↑U⁻¹ : V →L[ℂ] V) (A_V.symm b)) := by
    intro ρ hρ_tr
    set hδ : (ρ - PL.ρ_s) ∈ tracelessSubspace d := by
      change (ρ - PL.ρ_s).trace = 0
      simp [Matrix.trace_sub, hρ_tr, PL.isDensity.2]
    set δ_sub : tracelessSubspace d := ⟨ρ - PL.ρ_s, hδ⟩
    set x : V := e δ_sub
    have hρ_split : ρ = PL.ρ_s + δ_sub.1 := by
      simp [δ_sub]
    have hLE_eq : (PL.L + E) ρ =
        (PL.restricted δ_sub + restrictTraceless E hE δ_sub + ⟨E PL.ρ_s, hE PL.ρ_s⟩).1 := by
      have hR : (PL.restricted δ_sub).1 = PL.L δ_sub.1 := rfl
      conv_lhs => rw [hρ_split]
      simp only [LinearMap.add_apply, map_add, PL.stationary, zero_add, Submodule.coe_add,
        hR, restrictTraceless, LinearMap.coe_mk, AddHom.coe_mk]
      abel
    have h0_iff : (PL.L + E) ρ = 0 ↔ A_V x + E_V x + b = 0 := by
      rw [hLE_eq]
      constructor
      · intro h
        have hsub0 : PL.restricted δ_sub + restrictTraceless E hE δ_sub +
            ⟨E PL.ρ_s, hE PL.ρ_s⟩ = 0 := Subtype.ext h
        have he0 := congrArg e hsub0
        simp only [map_add, map_zero] at he0
        rw [← transportEquiv_apply e PL.restricted δ_sub,
          ← transportEndo_apply e (restrictTraceless E hE) δ_sub] at he0
        exact he0
      · intro h
        have he0 : e (PL.restricted δ_sub + restrictTraceless E hE δ_sub +
            ⟨E PL.ρ_s, hE PL.ρ_s⟩) = 0 := by
          simp only [map_add]
          rw [← transportEquiv_apply e PL.restricted δ_sub,
            ← transportEndo_apply e (restrictTraceless E hE) δ_sub]
          exact h
        have hsub0 := e.injective (he0.trans (map_zero e).symm)
        exact congrArg Subtype.val hsub0
    rw [h0_iff]
    constructor
    · intro h
      have h1 : A_V.symm (A_V x + E_V x + b) = 0 := by rw [h, map_zero]
      simp only [map_add, ContinuousLinearEquiv.symm_apply_apply] at h1
      have h2 : (U : V →L[ℂ] V) x = -(A_V.symm b) := by
        rw [hU_val, ContinuousLinearMap.add_apply, ContinuousLinearMap.one_apply]
        change x + A_V.symm (E_V x) = -(A_V.symm b)
        exact eq_neg_of_add_eq_zero_left h1
      have h3 := congrArg (fun v => (↑U⁻¹ : V →L[ℂ] V) v) h2
      dsimp only at h3
      have hUinvU : (↑U⁻¹ : V →L[ℂ] V) ((U : V →L[ℂ] V) x) = x := by
        change ((↑U⁻¹ : V →L[ℂ] V) * (U : V →L[ℂ] V)) x = x
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one, ContinuousLinearMap.one_apply]
      rw [hUinvU, map_neg] at h3
      exact h3
    · intro hx
      have h1 : (U : V →L[ℂ] V) x = -(A_V.symm b) := by
        rw [hx, map_neg]
        have hUUinv : (U : V →L[ℂ] V) ((↑U⁻¹ : V →L[ℂ] V) (A_V.symm b)) = A_V.symm b := by
          change ((U : V →L[ℂ] V) * (↑U⁻¹ : V →L[ℂ] V)) (A_V.symm b) = A_V.symm b
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one, ContinuousLinearMap.one_apply]
        rw [hUUinv]
      rw [hU_val, ContinuousLinearMap.add_apply, ContinuousLinearMap.one_apply] at h1
      change x + A_V.symm (E_V x) = -(A_V.symm b) at h1
      have h2 : A_V (x + A_V.symm (E_V x)) = A_V (-(A_V.symm b)) := congrArg A_V h1
      simp only [map_add, map_neg, ContinuousLinearEquiv.apply_symm_apply] at h2
      rw [h2, neg_add_cancel]
  -- Construct the unique stationary trace-1 operator ρ₀
  set x₀ : V := -((↑U⁻¹ : V →L[ℂ] V) (A_V.symm b))
  set ρ₀ : Mat d := PL.ρ_s + (e.symm x₀).1
  have hρ₀_tr : ρ₀.trace = 1 := by
    simp only [ρ₀, Matrix.trace_add, PL.isDensity.2]
    have h0 : (e.symm x₀).1.trace = 0 := (e.symm x₀).2
    rw [h0, add_zero]
  have hρ₀_stat : (PL.L + E) ρ₀ = 0 := by
    rw [hchar ρ₀ hρ₀_tr]
    have hsub : (⟨ρ₀ - PL.ρ_s, by
        change (ρ₀ - PL.ρ_s).trace = 0
        simp [Matrix.trace_sub, hρ₀_tr, PL.isDensity.2]⟩ : tracelessSubspace d) = e.symm x₀ := by
      apply Subtype.ext
      simp [ρ₀]
    rw [hsub, LinearEquiv.apply_symm_apply]
  have huniq : ∀ ρ : Mat d, ρ.trace = 1 → (PL.L + E) ρ = 0 → ρ = ρ₀ := by
    intro ρ hρ_tr hρ_stat
    have hx := (hchar ρ hρ_tr).mp hρ_stat
    have hsub : (⟨ρ - PL.ρ_s, by
        change (ρ - PL.ρ_s).trace = 0
        simp [Matrix.trace_sub, hρ_tr, PL.isDensity.2]⟩ : tracelessSubspace d) = e.symm x₀ := by
      apply e.injective
      rw [hx, LinearEquiv.apply_symm_apply]
    have hval := congrArg Subtype.val hsub
    change ρ - PL.ρ_s = (e.symm x₀).1 at hval
    calc ρ = PL.ρ_s + (ρ - PL.ρ_s) := by abel
      _ = PL.ρ_s + (e.symm x₀).1 := by rw [hval]
  refine ⟨hε₀_pos, hM_lt, ⟨ρ₀, ⟨hρ₀_tr, hρ₀_stat⟩, fun ρ ⟨h1, h2⟩ => huniq ρ h1 h2⟩, ?_⟩
  intro ρ_tilde hρ_tr hρ_stat
  have hx := (hchar ρ_tilde hρ_tr).mp hρ_stat
  have h1mM_pos : 0 < 1 - ‖M‖ := sub_pos.mpr hM_lt
  have hε₀_sub_pos : 0 < ε₀ - ‖E_V‖ := sub_pos.mpr hE_lt
  -- First Neumann stability inequality
  have hineq1 :
      ‖e ⟨ρ_tilde - PL.ρ_s, by
        change (ρ_tilde - PL.ρ_s).trace = 0
        simp [Matrix.trace_sub, hρ_tr, PL.isDensity.2]⟩‖ ≤
      ‖e ⟨PL.drazinMap (E PL.ρ_s), PL.drazinMap_trace_zero (E PL.ρ_s)⟩‖ / (1 - ‖M‖) := by
    rw [hx, norm_neg, ← hDrazin_eq, div_eq_inv_mul]
    calc ‖(↑U⁻¹ : V →L[ℂ] V) (A_V.symm b)‖
        ≤ ‖(↑U⁻¹ : V →L[ℂ] V)‖ * ‖A_V.symm b‖ := (↑U⁻¹ : V →L[ℂ] V).le_opNorm _
      _ ≤ (1 - ‖M‖)⁻¹ * ‖A_V.symm b‖ := by gcongr
  -- Second Neumann stability inequality
  have hineq2 :
      ‖e ⟨PL.drazinMap (E PL.ρ_s), PL.drazinMap_trace_zero (E PL.ρ_s)⟩‖ / (1 - ‖M‖) ≤
      ‖e ⟨E PL.ρ_s, hE PL.ρ_s⟩‖ / (ε₀ - ‖E_V‖) := by
    rw [← hDrazin_eq]
    have hnum : ‖A_V.symm b‖ ≤ ‖A_V.symm.toContinuousLinearMap‖ * ‖b‖ :=
      A_V.symm.toContinuousLinearMap.le_opNorm b
    have hden_le : ‖A_V.symm.toContinuousLinearMap‖ * (ε₀ - ‖E_V‖) ≤ 1 - ‖M‖ := by
      have hcomp : ‖M‖ ≤ ‖A_V.symm.toContinuousLinearMap‖ * ‖E_V‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      have hmul : ‖A_V.symm.toContinuousLinearMap‖ * ε₀ = 1 :=
        mul_inv_cancel₀ (ne_of_gt hAsymm_pos)
      nlinarith
    have hden_pos : 0 < ‖A_V.symm.toContinuousLinearMap‖ * (ε₀ - ‖E_V‖) :=
      mul_pos hAsymm_pos hε₀_sub_pos
    calc ‖A_V.symm b‖ / (1 - ‖M‖)
        ≤ (‖A_V.symm.toContinuousLinearMap‖ * ‖b‖) /
            (‖A_V.symm.toContinuousLinearMap‖ * (ε₀ - ‖E_V‖)) := by
          exact div_le_div₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hnum hden_pos hden_le
      _ = ‖b‖ / (ε₀ - ‖E_V‖) :=
          mul_div_mul_left _ _ (ne_of_gt hAsymm_pos)
  refine ⟨hineq1, hineq2, ?_, ?_⟩
  · -- Hermiticity preservation
    intro hE_herm
    have hρH_tr : (ρ_tildeᴴ).trace = 1 := by
      rw [Matrix.trace_conjTranspose, hρ_tr, star_one]
    have hρH_stat : (PL.L + E) ρ_tildeᴴ = 0 := by
      simp only [LinearMap.add_apply]
      rw [← PL.isHermiticityPreserving ρ_tilde, ← hE_herm ρ_tilde,
        ← Matrix.conjTranspose_add]
      have h0 : PL.L ρ_tilde + E ρ_tilde = 0 := hρ_stat
      rw [h0, Matrix.conjTranspose_zero]
    have h1 := huniq ρ_tilde hρ_tr hρ_stat
    have h2 := huniq ρ_tildeᴴ hρH_tr hρH_stat
    exact h2.trans h1.symm
  · -- Stationary density-matrix uniqueness
    intro σ hσ hσ_stat
    have h1 := huniq ρ_tilde hρ_tr hρ_stat
    have h2 := huniq σ hσ.2 hσ_stat
    exact h1.trans h2.symm

end QIMP.PseudospectrumStability

end
