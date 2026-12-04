import LeanProofs.PseudospectrumAdiabatic.Spec
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.FundThmCalculus

namespace QIMP.PseudospectrumAdiabatic

open Filter Topology intervalIntegral

/-! ## Part A: Exact Calculus, Subspace-Invariance, and Drazin-Derivative Identities -/

section PartA

private lemma hasDerivAt_const_zero_unique {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : ℝ → W} {f' : W} {t : ℝ}
    (hf : HasDerivAt f f' t) (h0 : ∀ᶠ u in nhds t, f u = 0) :
    f' = 0 :=
  hf.unique ((hasDerivAt_const t (0 : W)).congr_of_eventuallyEq h0)

private lemma hasDerivAt_const_unique {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : ℝ → W} {f' c : W} {t : ℝ}
    (hf : HasDerivAt f f' t) (hc : ∀ᶠ u in nhds t, f u = c) :
    f' = 0 :=
  hf.unique ((hasDerivAt_const t c).congr_of_eventuallyEq hc)

private lemma partA_proof : PartADrazinIdentities := by
  intro V _ _ τ L dL Lsharp ddL_s ρ dρ ddρ_s w_s s
    hτL hLρ hτρ hLLs hLsL hτLs hdL hddL hdρ hddρ hw
  -- Step 1: Eventually near s, τ (Lsharp t X) = 0 for all X, since τ (ρ t) = 1 implies ρ t ≠ 0.
  have hτLsharp_ev : ∀ᶠ t in nhds s, ∀ X : V, τ (Lsharp t X) = 0 := by
    filter_upwards [hτρ, hτLs] with t hτρt hτLst X
    have hρne : ρ t ≠ 0 := by
      intro h0
      have : τ (ρ t) = 0 := by rw [h0, map_zero]
      linarith
    exact (smul_eq_zero.mp (hτLst X)).resolve_right hρne
  have hτLsharp_s : ∀ X : V, τ (Lsharp s X) = 0 := hτLsharp_ev.self_of_nhds
  -- Step 2: Differentiate τ (L t X) = 0 eventually near s to get τ (dL t X) = 0 eventually near s.
  have hτdL_ev : ∀ X : V, ∀ᶠ t in nhds s, τ (dL t X) = 0 := by
    intro X
    have hτLX_ev : ∀ᶠ t in nhds s, ∀ᶠ u in nhds t, τ (L u X) = 0 :=
      (hτL.mono fun u hu => hu X).eventually_nhds
    filter_upwards [hdL, hτLX_ev] with t hdLt h0
    have h1 : HasDerivAt (fun u => L u X) (dL t X) t := by
      simpa using hdLt.clm_apply (hasDerivAt_const t X)
    have h2 : HasDerivAt (fun u => τ (L u X)) (τ (dL t X)) t :=
      τ.hasFDerivAt.comp_hasDerivAt t h1
    exact hasDerivAt_const_zero_unique h2 h0
  have hτdL_s : ∀ X : V, τ (dL s X) = 0 := fun X => (hτdL_ev X).self_of_nhds
  -- Step 3: Differentiate τ (dL t X) = 0 at s to get τ (ddL_s X) = 0.
  have hτddL_s : ∀ X : V, τ (ddL_s X) = 0 := by
    intro X
    have h1 : HasDerivAt (fun u => dL u X) (ddL_s X) s := by
      simpa using hddL.clm_apply (hasDerivAt_const s X)
    have h2 : HasDerivAt (fun u => τ (dL u X)) (τ (ddL_s X)) s :=
      τ.hasFDerivAt.comp_hasDerivAt s h1
    exact hasDerivAt_const_zero_unique h2 (hτdL_ev X)
  -- Step 4: Differentiate τ (ρ t) = 1 eventually near s to get τ (dρ t) = 0 eventually near s.
  have hτdρ_ev : ∀ᶠ t in nhds s, τ (dρ t) = 0 := by
    filter_upwards [hdρ, hτρ.eventually_nhds] with t hdρt h1
    have hderiv : HasDerivAt (fun u => τ (ρ u)) (τ (dρ t)) t :=
      τ.hasFDerivAt.comp_hasDerivAt t hdρt
    exact hasDerivAt_const_unique hderiv h1
  have hτdρ_s : τ (dρ s) = 0 := hτdρ_ev.self_of_nhds
  -- Step 5: Differentiate τ (dρ t) = 0 at s to get τ ddρ_s = 0.
  have hτddρ_s : τ ddρ_s = 0 :=
    hasDerivAt_const_zero_unique (τ.hasFDerivAt.comp_hasDerivAt s hddρ) hτdρ_ev
  -- Step 6: Differentiate τ (Lsharp t (dρ t)) = 0 at s to get τ w_s = 0.
  have hτw_s : τ w_s = 0 := by
    have h0 : ∀ᶠ t in nhds s, τ (Lsharp t (dρ t)) = 0 :=
      hτLsharp_ev.mono fun t ht => ht (dρ t)
    exact hasDerivAt_const_zero_unique (τ.hasFDerivAt.comp_hasDerivAt s hw) h0
  -- Step 7: Differentiate L t (ρ t) = 0 eventually near s to get dL t (ρ t) + L t (dρ t) = 0.
  have hLdρ_ev : ∀ᶠ t in nhds s, dL t (ρ t) + L t (dρ t) = 0 := by
    filter_upwards [hdL, hdρ, hLρ.eventually_nhds] with t hdLt hdρt h0
    have hderiv : HasDerivAt (fun u => L u (ρ u)) (dL t (ρ t) + L t (dρ t)) t :=
      hdLt.clm_apply hdρt
    exact hasDerivAt_const_zero_unique hderiv h0
  have hLsL_s : ∀ X : V, Lsharp s (L s X) = X - τ X • ρ s := hLsL.self_of_nhds
  have hdL_s : HasDerivAt L (dL s) s := hdL.self_of_nhds
  have hdρ_s : HasDerivAt ρ (dρ s) s := hdρ.self_of_nhds
  -- Apply Lsharp s to L s (dρ s) = -(dL s (ρ s)).
  have hdρ_id : dρ s = -(Lsharp s (dL s (ρ s))) := by
    have hsum : dL s (ρ s) + L s (dρ s) = 0 := hLdρ_ev.self_of_nhds
    have hEq : L s (dρ s) = -(dL s (ρ s)) := eq_neg_of_add_eq_zero_right hsum
    have hInv : Lsharp s (L s (dρ s)) = dρ s := by
      rw [hLsL_s (dρ s), hτdρ_s, zero_smul, sub_zero]
    rw [← hInv, hEq, map_neg]
  -- Step 8: Apply Lsharp s to hdρ_id.
  have hLsharp_dρ_id : Lsharp s (dρ s) = -(Lsharp s (Lsharp s (dL s (ρ s)))) := by
    rw [hdρ_id, map_neg]
  -- Step 9: Differentiate dL t (ρ t) + L t (dρ t) = 0 at s.
  have hddρ_id : ddρ_s = -(Lsharp s (ddL_s (ρ s))) - (2 : ℝ) • Lsharp s (dL s (dρ s)) := by
    have h1 : HasDerivAt (fun u => dL u (ρ u)) (ddL_s (ρ s) + dL s (dρ s)) s :=
      hddL.clm_apply hdρ_s
    have h2 : HasDerivAt (fun u => L u (dρ u)) (dL s (dρ s) + L s ddρ_s) s :=
      hdL_s.clm_apply hddρ
    have hsum : (ddL_s (ρ s) + dL s (dρ s)) + (dL s (dρ s) + L s ddρ_s) = 0 :=
      hasDerivAt_const_zero_unique (h1.add h2) hLdρ_ev
    have hLddρ : L s ddρ_s = -(ddL_s (ρ s)) - (2 : ℝ) • dL s (dρ s) := by
      rw [two_smul]
      have h' : L s ddρ_s + (ddL_s (ρ s) + (dL s (dρ s) + dL s (dρ s))) = 0 := by
        simpa [add_assoc, add_left_comm, add_comm] using hsum
      have h'' := eq_neg_of_add_eq_zero_left h'
      simpa [neg_add, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h''
    have hInv : Lsharp s (L s ddρ_s) = ddρ_s := by
      rw [hLsL_s ddρ_s, hτddρ_s, zero_smul, sub_zero]
    rw [← hInv, hLddρ, map_sub, map_neg, map_smul]
  -- Step 10: Differentiate L t (Lsharp t (dρ t)) = dρ t at s.
  have hw_id : w_s = drazinDerivTerm (Lsharp s) (dL s) (ddL_s (ρ s)) (dρ s) := by
    have hEq_ev : (fun t => L t (Lsharp t (dρ t))) =ᶠ[nhds s] dρ := by
      filter_upwards [hLLs, hτdρ_ev] with t hLLst hτdρt
      rw [hLLst (dρ t), hτdρt, zero_smul, sub_zero]
    have hLHS : HasDerivAt (fun t => L t (Lsharp t (dρ t))) (dL s (Lsharp s (dρ s)) + L s w_s) s :=
      hdL_s.clm_apply hw
    have hRHS : HasDerivAt (fun t => L t (Lsharp t (dρ t))) ddρ_s s :=
      hddρ.congr_of_eventuallyEq hEq_ev
    have hLw : dL s (Lsharp s (dρ s)) + L s w_s = ddρ_s := hLHS.unique hRHS
    have hLw' : L s w_s = ddρ_s - dL s (Lsharp s (dρ s)) := eq_sub_of_add_eq' hLw
    have hInv : Lsharp s (L s w_s) = w_s := by
      rw [hLsL_s w_s, hτw_s, zero_smul, sub_zero]
    rw [← hInv, hLw', map_sub, hddρ_id, map_sub, map_neg, map_smul]
    rfl
  exact ⟨hτLsharp_s, hτdL_s, hτddL_s, hτdρ_s, hτddρ_s, hτw_s,
    hdρ_id, hLsharp_dρ_id, hddρ_id, hw_id⟩

end PartA

/-! ## Part B: Non-Normal Pseudospectral Stability & Exact Factor-of-3 Norm Bounds -/

section PartB

private lemma partB_proof : PartBPseudospectralNormBounds := by
  intro E _ _ _ L₀ Lsharp dL dL_rho ddL_rho drho hcomp1 _ hdrho
  have hLsharp_pos : 0 < ‖Lsharp‖ := by
    have hid : (1 : ℝ) ≤ ‖Lsharp‖ * ‖L₀‖ := by
      have h1 : ‖ContinuousLinearMap.id ℝ E‖ = 1 := ContinuousLinearMap.norm_id
      rw [← h1, ← hcomp1]
      exact ContinuousLinearMap.opNorm_comp_le Lsharp L₀
    have hne : ‖Lsharp‖ ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hid
      linarith
    exact lt_of_le_of_ne (norm_nonneg Lsharp) (Ne.symm hne)
  have heps_pos : 0 < eps0 Lsharp := inv_pos.mpr hLsharp_pos
  have hstab : ∀ X : E, eps0 Lsharp * ‖X‖ ≤ ‖L₀ X‖ := by
    intro X
    have hX : Lsharp (L₀ X) = X := by
      have := congr_arg (fun f : E →L[ℝ] E => f X) hcomp1
      simpa using this
    have hle : ‖X‖ ≤ ‖Lsharp‖ * ‖L₀ X‖ := by
      calc
        ‖X‖ = ‖Lsharp (L₀ X)‖ := by rw [hX]
        _ ≤ ‖Lsharp‖ * ‖L₀ X‖ := Lsharp.le_opNorm (L₀ X)
    rw [eps0]
    exact (inv_mul_le_iff₀ hLsharp_pos).mpr hle
  have hdrho_norm : ‖drho‖ ≤ ‖Lsharp‖ * ‖dL_rho‖ := by
    rw [hdrho, norm_neg]
    exact Lsharp.le_opNorm dL_rho
  have hdrho_bound : ‖drho‖ ≤ ‖dL_rho‖ / eps0 Lsharp := by
    rw [eps0, div_inv_eq_mul, mul_comm]
    exact hdrho_norm
  have hLsharp_drho_norm : ‖Lsharp drho‖ ≤ ‖Lsharp‖ ^ 2 * ‖dL_rho‖ := by
    calc
      ‖Lsharp drho‖ ≤ ‖Lsharp‖ * ‖drho‖ := Lsharp.le_opNorm drho
      _ ≤ ‖Lsharp‖ * (‖Lsharp‖ * ‖dL_rho‖) :=
        mul_le_mul_of_nonneg_left hdrho_norm (norm_nonneg Lsharp)
      _ = ‖Lsharp‖ ^ 2 * ‖dL_rho‖ := by ring
  have hLsharp_drho_bound : ‖Lsharp drho‖ ≤ ‖dL_rho‖ / (eps0 Lsharp) ^ 2 := by
    rw [eps0, inv_pow, div_inv_eq_mul, mul_comm]
    exact hLsharp_drho_norm
  have hdrazin_bound :
      ‖drazinDerivTerm Lsharp dL ddL_rho drho‖ ≤
        dBound ‖ddL_rho‖ ‖dL‖ ‖dL_rho‖ (eps0 Lsharp) := by
    have h1 : ‖-(Lsharp (Lsharp ddL_rho))‖ ≤ ‖Lsharp‖ ^ 2 * ‖ddL_rho‖ := by
      rw [norm_neg]
      calc
        ‖Lsharp (Lsharp ddL_rho)‖ ≤ ‖Lsharp‖ * ‖Lsharp ddL_rho‖ := Lsharp.le_opNorm _
        _ ≤ ‖Lsharp‖ * (‖Lsharp‖ * ‖ddL_rho‖) :=
          mul_le_mul_of_nonneg_left (Lsharp.le_opNorm _) (norm_nonneg _)
        _ = ‖Lsharp‖ ^ 2 * ‖ddL_rho‖ := by ring
    have h2 : ‖(2 : ℝ) • Lsharp (Lsharp (dL drho))‖ ≤
        2 * ‖Lsharp‖ ^ 3 * ‖dL‖ * ‖dL_rho‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have hinner : ‖Lsharp (Lsharp (dL drho))‖ ≤ ‖Lsharp‖ ^ 3 * ‖dL‖ * ‖dL_rho‖ := by
        calc
          ‖Lsharp (Lsharp (dL drho))‖ ≤ ‖Lsharp‖ * ‖Lsharp (dL drho)‖ := Lsharp.le_opNorm _
          _ ≤ ‖Lsharp‖ * (‖Lsharp‖ * ‖dL drho‖) :=
            mul_le_mul_of_nonneg_left (Lsharp.le_opNorm _) (norm_nonneg _)
          _ ≤ ‖Lsharp‖ * (‖Lsharp‖ * (‖dL‖ * ‖drho‖)) := by
            gcongr
            exact dL.le_opNorm drho
          _ ≤ ‖Lsharp‖ * (‖Lsharp‖ * (‖dL‖ * (‖Lsharp‖ * ‖dL_rho‖))) := by
            gcongr
          _ = ‖Lsharp‖ ^ 3 * ‖dL‖ * ‖dL_rho‖ := by ring
      linarith
    have h3 : ‖Lsharp (dL (Lsharp drho))‖ ≤ ‖Lsharp‖ ^ 3 * ‖dL‖ * ‖dL_rho‖ := by
      calc
        ‖Lsharp (dL (Lsharp drho))‖ ≤ ‖Lsharp‖ * ‖dL (Lsharp drho)‖ := Lsharp.le_opNorm _
        _ ≤ ‖Lsharp‖ * (‖dL‖ * ‖Lsharp drho‖) :=
          mul_le_mul_of_nonneg_left (dL.le_opNorm _) (norm_nonneg _)
        _ ≤ ‖Lsharp‖ * (‖dL‖ * (‖Lsharp‖ ^ 2 * ‖dL_rho‖)) := by
          gcongr
        _ = ‖Lsharp‖ ^ 3 * ‖dL‖ * ‖dL_rho‖ := by ring
    have htri :
        ‖drazinDerivTerm Lsharp dL ddL_rho drho‖ ≤
          ‖-(Lsharp (Lsharp ddL_rho))‖ +
          ‖(2 : ℝ) • Lsharp (Lsharp (dL drho))‖ +
          ‖Lsharp (dL (Lsharp drho))‖ := by
      unfold drazinDerivTerm
      calc
        ‖-(Lsharp (Lsharp ddL_rho)) - (2 : ℝ) • Lsharp (Lsharp (dL drho)) -
            Lsharp (dL (Lsharp drho))‖
          ≤ ‖-(Lsharp (Lsharp ddL_rho)) - (2 : ℝ) • Lsharp (Lsharp (dL drho))‖ +
            ‖Lsharp (dL (Lsharp drho))‖ := norm_sub_le _ _
        _ ≤ (‖-(Lsharp (Lsharp ddL_rho))‖ + ‖(2 : ℝ) • Lsharp (Lsharp (dL drho))‖) +
            ‖Lsharp (dL (Lsharp drho))‖ := add_le_add_right (norm_sub_le _ _) _
    have hdBound_eq :
        dBound ‖ddL_rho‖ ‖dL‖ ‖dL_rho‖ (eps0 Lsharp) =
          ‖Lsharp‖ ^ 2 * ‖ddL_rho‖ + 3 * ‖Lsharp‖ ^ 3 * ‖dL‖ * ‖dL_rho‖ := by
      unfold dBound eps0
      rw [inv_pow, inv_pow, div_inv_eq_mul, div_inv_eq_mul]
      ring
    rw [hdBound_eq]
    linarith
  exact ⟨hLsharp_pos, heps_pos, hstab, hdrho_bound, hLsharp_drho_bound, hdrazin_bound⟩

end PartB

/-! ## Part C: Vector-Valued Bochner Integral Adiabatic Bound (Eq. `eq:ps-adiabatic-bound`) -/

section PartC

private lemma partC_proof : PartCAdiabaticIntegralBound := by
  intro E _ _ _ _ T s L₀ Lsharp dL U dL_rho ddL_rho drho w err
    hT hs herr hU hcomp1 hcomp2 hdrho hw hContUw hContD
  have hs0 : (0 : ℝ) ≤ s := hs.1
  have h1T_nonneg : (0 : ℝ) ≤ 1 / T := div_nonneg zero_le_one (le_of_lt hT)
  -- Pointwise Part B bounds at s, at 0, and on [0, s].
  have hBs := partB_proof E (L₀ s) (Lsharp s) (dL s) (dL_rho s) (ddL_rho s) (drho s)
    (hcomp1 s ⟨hs0, le_rfl⟩) (hcomp2 s ⟨hs0, le_rfl⟩) (hdrho s ⟨hs0, le_rfl⟩)
  have hB0 := partB_proof E (L₀ 0) (Lsharp 0) (dL 0) (dL_rho 0) (ddL_rho 0) (drho 0)
    (hcomp1 0 ⟨le_rfl, hs0⟩) (hcomp2 0 ⟨le_rfl, hs0⟩) (hdrho 0 ⟨le_rfl, hs0⟩)
  have hterm_s : ‖Lsharp s (drho s)‖ ≤ ‖dL_rho s‖ / (eps0 (Lsharp s)) ^ 2 := hBs.2.2.2.2.1
  have hterm_0 : ‖U 0 (Lsharp 0 (drho 0))‖ ≤ ‖dL_rho 0‖ / (eps0 (Lsharp 0)) ^ 2 := by
    calc
      ‖U 0 (Lsharp 0 (drho 0))‖ ≤ ‖U 0‖ * ‖Lsharp 0 (drho 0)‖ := (U 0).le_opNorm _
      _ ≤ 1 * ‖Lsharp 0 (drho 0)‖ :=
        mul_le_mul_of_nonneg_right (hU 0 ⟨le_rfl, hs0⟩) (norm_nonneg _)
      _ = ‖Lsharp 0 (drho 0)‖ := one_mul _
      _ ≤ ‖dL_rho 0‖ / (eps0 (Lsharp 0)) ^ 2 := hB0.2.2.2.2.1
  have hint_bound :
      ‖∫ r in (0 : ℝ)..s, U r (w r)‖ ≤
        ∫ r in (0 : ℝ)..s, dBound ‖ddL_rho r‖ ‖dL r‖ ‖dL_rho r‖ (eps0 (Lsharp r)) := by
    calc
      ‖∫ r in (0 : ℝ)..s, U r (w r)‖ ≤ ∫ r in (0 : ℝ)..s, ‖U r (w r)‖ :=
        intervalIntegral.norm_integral_le_integral_norm hs0
      _ ≤ ∫ r in (0 : ℝ)..s, dBound ‖ddL_rho r‖ ‖dL r‖ ‖dL_rho r‖ (eps0 (Lsharp r)) := by
        refine intervalIntegral.integral_mono_on hs0
          (hContUw.norm.intervalIntegrable_of_Icc hs0)
          (hContD.intervalIntegrable_of_Icc hs0) ?_
        intro r hr
        have hBr := partB_proof E (L₀ r) (Lsharp r) (dL r) (dL_rho r) (ddL_rho r) (drho r)
          (hcomp1 r hr) (hcomp2 r hr) (hdrho r hr)
        calc
          ‖U r (w r)‖ ≤ ‖U r‖ * ‖w r‖ := (U r).le_opNorm _
          _ ≤ 1 * ‖w r‖ := mul_le_mul_of_nonneg_right (hU r hr) (norm_nonneg _)
          _ = ‖w r‖ := one_mul _
          _ = ‖drazinDerivTerm (Lsharp r) (dL r) (ddL_rho r) (drho r)‖ := by rw [hw r hr]
          _ ≤ dBound ‖ddL_rho r‖ ‖dL r‖ ‖dL_rho r‖ (eps0 (Lsharp r)) := hBr.2.2.2.2.2
  have herr_tri :
      ‖err‖ ≤
        (1 / T) * ‖Lsharp s (drho s)‖ +
        (1 / T) * ‖U 0 (Lsharp 0 (drho 0))‖ +
        (1 / T) * ‖∫ r in (0 : ℝ)..s, U r (w r)‖ := by
    rw [herr]
    have hnorm_smul : ∀ v : E, ‖(1 / T) • v‖ = (1 / T) * ‖v‖ := fun v => by
      rw [norm_smul, Real.norm_of_nonneg h1T_nonneg]
    calc
      ‖(1 / T) • Lsharp s (drho s) - (1 / T) • U 0 (Lsharp 0 (drho 0)) -
          (1 / T) • ∫ r in (0 : ℝ)..s, U r (w r)‖
        ≤ ‖(1 / T) • Lsharp s (drho s) - (1 / T) • U 0 (Lsharp 0 (drho 0))‖ +
          ‖(1 / T) • ∫ r in (0 : ℝ)..s, U r (w r)‖ := norm_sub_le _ _
      _ ≤ (‖(1 / T) • Lsharp s (drho s)‖ + ‖(1 / T) • U 0 (Lsharp 0 (drho 0))‖) +
          ‖(1 / T) • ∫ r in (0 : ℝ)..s, U r (w r)‖ :=
        add_le_add_right (norm_sub_le _ _) _
      _ = (1 / T) * ‖Lsharp s (drho s)‖ +
          (1 / T) * ‖U 0 (Lsharp 0 (drho 0))‖ +
          (1 / T) * ‖∫ r in (0 : ℝ)..s, U r (w r)‖ := by
        simp only [hnorm_smul]
  calc
    ‖err‖ ≤ (1 / T) * ‖Lsharp s (drho s)‖ +
            (1 / T) * ‖U 0 (Lsharp 0 (drho 0))‖ +
            (1 / T) * ‖∫ r in (0 : ℝ)..s, U r (w r)‖ := herr_tri
    _ ≤ (1 / T) * (‖dL_rho s‖ / (eps0 (Lsharp s)) ^ 2) +
        (1 / T) * (‖dL_rho 0‖ / (eps0 (Lsharp 0)) ^ 2) +
        (1 / T) * ∫ r in (0 : ℝ)..s,
          dBound ‖ddL_rho r‖ ‖dL r‖ ‖dL_rho r‖ (eps0 (Lsharp r)) := by
      gcongr
    _ = (1 / T) * (
          ‖dL_rho s‖ / (eps0 (Lsharp s)) ^ 2 +
          ‖dL_rho 0‖ / (eps0 (Lsharp 0)) ^ 2 +
          ∫ r in (0 : ℝ)..s, dBound ‖ddL_rho r‖ ‖dL r‖ ‖dL_rho r‖ (eps0 (Lsharp r))) := by
      ring

end PartC

/-- Main target theorem for `thm:ps-non-normal-adiabatic`. -/
theorem target_theorem : TargetProp :=
  ⟨partA_proof, partB_proof, partC_proof⟩

/-! ## Non-Vacuity Witness: 4D/3D Driven Damped Qubit at a 2×2 Jordan-Block LEP -/

noncomputable section Witness

private abbrev E3 := ℝ × (ℝ × ℝ)
private abbrev V4 := ℝ × E3

private def mkCLM3 (f : E3 →ₗ[ℝ] E3) : E3 →L[ℝ] E3 :=
  f.toContinuousLinearMap

private def mkCLM4 (f : V4 →ₗ[ℝ] V4) : V4 →L[ℝ] V4 :=
  f.toContinuousLinearMap

private def wτ : V4 →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ E3

-- 3D Bloch matrix B(t) = B₀ + t • B₁ with exact 2×2 Jordan block at t = 0:
--   B₀ (x, y, z) = (-3x + y, -3y, -3z)
--   B₁ (x, y, z) = (0, z, 0)
private def wB₀ : E3 →L[ℝ] E3 :=
  mkCLM3
    { toFun := fun v => (-3 * v.1 + v.2.1, (-3 * v.2.1, -3 * v.2.2))
      map_add' := fun a b => by ext <;> dsimp <;> ring
      map_smul' := fun c a => by ext <;> dsimp <;> ring }

private def wB₁ : E3 →L[ℝ] E3 :=
  mkCLM3
    { toFun := fun v => (0, (v.2.2, 0))
      map_add' := fun a b => by ext <;> dsimp <;> ring
      map_smul' := fun c a => by ext <;> dsimp <;> ring }

private def wB (t : ℝ) : E3 →L[ℝ] E3 :=
  wB₀ + t • wB₁

private def wdB (_ : ℝ) : E3 →L[ℝ] E3 :=
  wB₁

-- Exact polynomial inverse Binv(t) = Binv₀ + t • Binv₁ for all t ∈ ℝ:
--   Binv₀ (x, y, z) = (-x/3 - y/9, -y/3, -z/3)
--   Binv₁ (x, y, z) = (-z/27, -z/9, 0)
private def wBinv₀ : E3 →L[ℝ] E3 :=
  mkCLM3
    { toFun := fun v => (-(1 / 3 : ℝ) * v.1 - (1 / 9 : ℝ) * v.2.1,
        (-(1 / 3 : ℝ) * v.2.1, -(1 / 3 : ℝ) * v.2.2))
      map_add' := fun a b => by ext <;> dsimp <;> ring
      map_smul' := fun c a => by ext <;> dsimp <;> ring }

private def wBinv₁ : E3 →L[ℝ] E3 :=
  mkCLM3
    { toFun := fun v => (-(1 / 27 : ℝ) * v.2.2, (-(1 / 9 : ℝ) * v.2.2, 0))
      map_add' := fun a b => by ext <;> dsimp <;> ring
      map_smul' := fun c a => by ext <;> dsimp <;> ring }

private def wBinv (t : ℝ) : E3 →L[ℝ] E3 :=
  wBinv₀ + t • wBinv₁

private lemma wBinv_comp_wB (t : ℝ) :
    (wBinv t).comp (wB t) = ContinuousLinearMap.id ℝ E3 := by
  refine ContinuousLinearMap.ext fun ⟨x, y, z⟩ => ?_
  ext <;> simp [wBinv, wB, wBinv₀, wBinv₁, wB₀, wB₁, mkCLM3] <;> ring

private lemma wB_comp_wBinv (t : ℝ) :
    (wB t).comp (wBinv t) = ContinuousLinearMap.id ℝ E3 := by
  refine ContinuousLinearMap.ext fun ⟨x, y, z⟩ => ?_
  ext <;> simp [wBinv, wB, wBinv₀, wBinv₁, wB₀, wB₁, mkCLM3] <;> ring

-- 4D Lindbladian L(t) = Lc₀ + t • Lc₁ + t^2 • Lc₂ + t^3 • Lc₃ corresponding to
--   L(t)(u, x) = (0, B(t)(x - u • r(t))), with r(t) = (0, 0, t + t^2).
private def wLc₀ : V4 →L[ℝ] V4 :=
  mkCLM4
    { toFun := fun X => (0, wB₀ X.2)
      map_add' := fun a b => by ext <;> simp [wB₀, mkCLM3] <;> ring
      map_smul' := fun c a => by ext <;> simp [wB₀, mkCLM3] }

private def wLc₁ : V4 →L[ℝ] V4 :=
  mkCLM4
    { toFun := fun X => (0, (0, (X.2.2.2, 3 * X.1)))
      map_add' := fun a b => by ext <;> dsimp <;> ring
      map_smul' := fun c a => by ext <;> dsimp <;> ring }

private def wLc₂ : V4 →L[ℝ] V4 :=
  mkCLM4
    { toFun := fun X => (0, (0, (-X.1, 3 * X.1)))
      map_add' := fun a b => by ext <;> dsimp <;> ring
      map_smul' := fun c a => by ext <;> dsimp <;> ring }

private def wLc₃ : V4 →L[ℝ] V4 :=
  mkCLM4
    { toFun := fun X => (0, (0, (-X.1, 0)))
      map_add' := fun a b => by ext <;> dsimp <;> ring
      map_smul' := fun c a => by ext <;> dsimp <;> ring }

private def wL (t : ℝ) : V4 →L[ℝ] V4 :=
  wLc₀ + t • wLc₁ + (t ^ 2) • wLc₂ + (t ^ 3) • wLc₃

private def wdL (t : ℝ) : V4 →L[ℝ] V4 :=
  wLc₁ + (2 * t) • wLc₂ + (3 * t ^ 2) • wLc₃

private def wddL₀ : V4 →L[ℝ] V4 :=
  (2 : ℝ) • wLc₂

-- Steady-state path ρ(t) = (1, (0, 0, t + t^2))
private def wr (t : ℝ) : E3 := (0, (0, t + t ^ 2))
private def wρ (t : ℝ) : V4 := (1, wr t)
private def wdrho (t : ℝ) : E3 := (0, (0, 1 + 2 * t))
private def wdρ (t : ℝ) : V4 := (0, wdrho t)
private def wddρ₀ : V4 := (0, (0, (0, 2)))

-- Drazin inverse Lsharp(t)(u, x) = (0, Binv(t)(x - u • r(t)))
private def wLsharp (t : ℝ) : V4 →L[ℝ] V4 :=
  mkCLM4
    { toFun := fun X => (0, wBinv t (X.2 - X.1 • wr t))
      map_add' := fun a b => by
        ext <;> simp [wBinv, wBinv₀, wBinv₁, wr, mkCLM3] <;> ring
      map_smul' := fun c a => by
        ext <;> simp [wBinv, wBinv₀, wBinv₁, wr, mkCLM3] <;> ring }

-- Restricted derivative vectors on E3:
--   dL_rho(t) = -B(t)(drho(t)) = (0, -t*(1+2t), 3*(1+2t))
--   ddL_rho(t) = ddL(t)(ρ(t)) = -2 dB(t)(drho(t)) - B(t)(0, 0, 2) = (0, -(2+6t), 6)
private def wdL_rho (t : ℝ) : E3 := (0, (-t * (1 + 2 * t), 3 * (1 + 2 * t)))
private def wddL_rho (t : ℝ) : E3 := (0, (-(2 + 6 * t), 6))
private def ww (t : ℝ) : E3 :=
  drazinDerivTerm (wBinv t) (wdB t) (wddL_rho t) (wdrho t)
private def ww₀ : V4 := (0, ww 0)

-- Strictly contractive semigroup propagator U(r) = exp(r - 1) • id on E3
private def wU (r : ℝ) : E3 →L[ℝ] E3 :=
  Real.exp (r - 1) • ContinuousLinearMap.id ℝ E3

private lemma wL_eq_B_sub (t : ℝ) (X : V4) :
    wL t X = (0, wB t (X.2 - X.1 • wr t)) := by
  rcases X with ⟨u, x, y, z⟩
  ext <;> simp [wL, wLc₀, wLc₁, wLc₂, wLc₃, wB, wB₀, wB₁, wr, mkCLM4, mkCLM3] <;> ring

private lemma ww_explicit (t : ℝ) :
    ww t = (-(1 + 4 * t) / 27, (-(1 + 4 * t) / 9, -(2 / 3 : ℝ))) := by
  ext <;>
    simp [ww, drazinDerivTerm, wBinv, wBinv₀, wBinv₁, wdB, wB₁, wddL_rho, wdrho, mkCLM3] <;>
    ring

private lemma wLsharp_dρ_explicit (t : ℝ) :
    wLsharp t (wdρ t) =
      (0, (-(t * (1 + 2 * t)) / 27, (-(t * (1 + 2 * t)) / 9, -(1 + 2 * t) / 3))) := by
  ext <;>
    simp [wLsharp, wdρ, wdrho, wBinv, wBinv₀, wBinv₁, wr, mkCLM4, mkCLM3] <;>
    ring

private lemma hasDerivAt_wL (t : ℝ) : HasDerivAt wL (wdL t) t := by
  have h0 : HasDerivAt (fun _ : ℝ => wLc₀) 0 t := hasDerivAt_const t wLc₀
  have h1 : HasDerivAt (fun r : ℝ => r • wLc₁) ((1 : ℝ) • wLc₁) t :=
    (hasDerivAt_id t).smul_const wLc₁
  have h2 : HasDerivAt (fun r : ℝ => (r ^ 2) • wLc₂) ((2 * t) • wLc₂) t := by
    have hp : HasDerivAt (fun r : ℝ => r ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t)
    exact hp.smul_const wLc₂
  have h3 : HasDerivAt (fun r : ℝ => (r ^ 3) • wLc₃) ((3 * t ^ 2) • wLc₃) t := by
    have hp : HasDerivAt (fun r : ℝ => r ^ 3) (3 * t ^ 2) t := by
      simpa using (hasDerivAt_pow 3 t)
    exact hp.smul_const wLc₃
  have hsum := ((h0.add h1).add h2).add h3
  simpa [wL, wdL] using hsum

private lemma hasDerivAt_wdL_zero : HasDerivAt wdL wddL₀ 0 := by
  have h1 : HasDerivAt (fun _ : ℝ => wLc₁) 0 (0 : ℝ) := hasDerivAt_const 0 wLc₁
  have h2 : HasDerivAt (fun r : ℝ => (2 * r) • wLc₂) ((2 : ℝ) • wLc₂) (0 : ℝ) := by
    have hp : HasDerivAt (fun r : ℝ => 2 * r) (2 : ℝ) (0 : ℝ) := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)
    exact hp.smul_const wLc₂
  have h3 : HasDerivAt (fun r : ℝ => (3 * r ^ 2) • wLc₃) ((0 : ℝ) • wLc₃) (0 : ℝ) := by
    have hp : HasDerivAt (fun r : ℝ => 3 * r ^ 2) (0 : ℝ) (0 : ℝ) := by
      simpa using ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (3 : ℝ))
    exact hp.smul_const wLc₃
  have hsum := (h1.add h2).add h3
  simpa [wdL, wddL₀] using hsum

private lemma hasDerivAt_wρ (t : ℝ) : HasDerivAt wρ (wdρ t) t := by
  have hz : HasDerivAt (fun r : ℝ => r + r ^ 2) (1 + 2 * t) t := by
    have h1 := hasDerivAt_id t
    have h2 : HasDerivAt (fun r : ℝ => r ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    exact h1.add h2
  have h23 := (hasDerivAt_const t (0 : ℝ)).prod hz
  have h123 := (hasDerivAt_const t (0 : ℝ)).prod h23
  exact (hasDerivAt_const t (1 : ℝ)).prod h123

private lemma hasDerivAt_wdρ_zero : HasDerivAt wdρ wddρ₀ 0 := by
  have hz : HasDerivAt (fun r : ℝ => 1 + 2 * r) (2 : ℝ) (0 : ℝ) := by
    have h1 := hasDerivAt_const (0 : ℝ) (1 : ℝ)
    have h2 : HasDerivAt (fun r : ℝ => 2 * r) (2 : ℝ) (0 : ℝ) := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)
    simpa using h1.add h2
  have h23 := (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prod hz
  have h123 := (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prod h23
  exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prod h123

private lemma hasDerivAt_wLsharp_dρ_zero :
    HasDerivAt (fun t => wLsharp t (wdρ t)) ww₀ 0 := by
  have heq : (fun t => wLsharp t (wdρ t)) =
      fun t => (0, (-(t * (1 + 2 * t)) / 27, (-(t * (1 + 2 * t)) / 9, -(1 + 2 * t) / 3))) := by
    funext t
    exact wLsharp_dρ_explicit t
  have hww₀ : ww₀ = (0, (-(1 / 27 : ℝ), (-(1 / 9 : ℝ), -(2 / 3 : ℝ)))) := by
    simp [ww₀, ww_explicit]
    norm_num
  rw [heq, hww₀]
  have hpoly : HasDerivAt (fun t : ℝ => t * (1 + 2 * t)) 1 0 := by
    have h1 := hasDerivAt_id (0 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ => 1 + 2 * t) 2 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add
        ((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ))
    simpa using h1.mul h2
  have hx : HasDerivAt (fun t : ℝ => -(t * (1 + 2 * t)) / 27) (-(1 / 27 : ℝ)) 0 := by
    simpa [neg_div] using (hpoly.neg.div_const (27 : ℝ))
  have hy : HasDerivAt (fun t : ℝ => -(t * (1 + 2 * t)) / 9) (-(1 / 9 : ℝ)) 0 := by
    simpa [neg_div] using (hpoly.neg.div_const (9 : ℝ))
  have hz : HasDerivAt (fun t : ℝ => -(1 + 2 * t) / 3) (-(2 / 3 : ℝ)) 0 := by
    have hlin : HasDerivAt (fun t : ℝ => 1 + 2 * t) 2 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add
        ((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ))
    simpa [neg_div] using (hlin.neg.div_const (3 : ℝ))
  exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prod (hx.prod (hy.prod hz))

private lemma wBinv_zero_norm_gt : (1 / 3 : ℝ) < ‖wBinv 0‖ := by
  let v : E3 := (1, (1, 0))
  have hv_norm : ‖v‖ = 1 := by
    simp [v, Prod.norm_def]
  have hval : wBinv 0 v = (-(4 / 9 : ℝ), (-(1 / 3 : ℝ), 0)) := by
    ext <;> simp [wBinv, wBinv₀, wBinv₁, v, mkCLM3]
    norm_num
  have hval_norm : (4 / 9 : ℝ) ≤ ‖wBinv 0 v‖ := by
    rw [hval, Prod.norm_def]
    refine le_trans ?_ (le_max_left _ _)
    norm_num
  have hle : ‖wBinv 0 v‖ ≤ ‖wBinv 0‖ * ‖v‖ := (wBinv 0).le_opNorm v
  rw [hv_norm, mul_one] at hle
  linarith

private lemma wU_norm (r : ℝ) : ‖wU r‖ = Real.exp (r - 1) := by
  have hexp_nonneg : (0 : ℝ) ≤ Real.exp (r - 1) := le_of_lt (Real.exp_pos _)
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ hexp_nonneg fun x => ?_
    change ‖Real.exp (r - 1) • x‖ ≤ Real.exp (r - 1) * ‖x‖
    rw [norm_smul, Real.norm_of_nonneg hexp_nonneg]
  · let e₁ : E3 := (1, (0, 0))
    have he₁ : ‖e₁‖ = 1 := by simp [e₁, Prod.norm_def]
    have hle : ‖wU r e₁‖ ≤ ‖wU r‖ * ‖e₁‖ := (wU r).le_opNorm e₁
    have hval : ‖wU r e₁‖ = Real.exp (r - 1) := by
      change ‖Real.exp (r - 1) • e₁‖ = Real.exp (r - 1)
      rw [norm_smul, Real.norm_of_nonneg hexp_nonneg, he₁, mul_one]
    rw [hval, he₁, mul_one] at hle
    exact hle

private lemma continuous_wBinv : Continuous wBinv := by
  unfold wBinv
  exact continuous_const.add (continuous_id.smul continuous_const)

private lemma continuous_wU : Continuous wU := by
  unfold wU
  exact (Real.continuous_exp.comp (continuous_id.sub continuous_const)).smul continuous_const

private lemma continuous_ww : Continuous ww := by
  have heq : ww = fun t => (-(1 + 4 * t) / 27, (-(1 + 4 * t) / 9, -(2 / 3 : ℝ))) := by
    funext t
    exact ww_explicit t
  rw [heq]
  fun_prop

private lemma wL_Lsharp_id (t : ℝ) (X : V4) :
    wL t (wLsharp t X) = X - wτ X • wρ t := by
  rcases X with ⟨u, x⟩
  have h1 : wLsharp t (u, x) = (0, wBinv t (x - u • wr t)) := rfl
  have hcomp : wB t (wBinv t (x - u • wr t)) = x - u • wr t := by
    have := congr_arg (fun f : E3 →L[ℝ] E3 => f (x - u • wr t)) (wB_comp_wBinv t)
    simpa using this
  rw [h1, wL_eq_B_sub]
  simp only [zero_smul, sub_zero, hcomp]
  ext <;> simp [wτ, wρ]

private lemma wLsharp_L_id (t : ℝ) (X : V4) :
    wLsharp t (wL t X) = X - wτ X • wρ t := by
  rcases X with ⟨u, x⟩
  rw [wL_eq_B_sub]
  have h1 : wLsharp t (0, wB t (x - u • wr t)) = (0, wBinv t (wB t (x - u • wr t))) := by
    change (0, wBinv t (wB t (x - u • wr t) - (0 : ℝ) • wr t)) = _
    simp only [zero_smul, sub_zero]
  have hcomp : wBinv t (wB t (x - u • wr t)) = x - u • wr t := by
    have := congr_arg (fun f : E3 →L[ℝ] E3 => f (x - u • wr t)) (wBinv_comp_wB t)
    simpa using this
  rw [h1, hcomp]
  ext <;> simp [wτ, wρ]

private lemma wB_zero_jordan_sq :
    (wB 0 + (3 : ℝ) • ContinuousLinearMap.id ℝ E3).comp
      (wB 0 + (3 : ℝ) • ContinuousLinearMap.id ℝ E3) = 0 := by
  refine ContinuousLinearMap.ext fun ⟨x, y, z⟩ => ?_
  (ext <;> simp [wB, wB₀, wB₁, mkCLM3]); ring

private lemma wdrho_eq_neg_Binv (r : ℝ) : wdrho r = -(wBinv r (wdL_rho r)) := by
  ext <;> simp [wdrho, wBinv, wBinv₀, wBinv₁, wdL_rho, mkCLM3] <;> ring

private lemma wBinv_norm_pos (r : ℝ) : 0 < ‖wBinv r‖ :=
  (partB_proof E3 (wB r) (wBinv r) (wdB r) (wdL_rho r) (wddL_rho r) (wdrho r)
    (wBinv_comp_wB r) (wB_comp_wBinv r) (wdrho_eq_neg_Binv r)).1

private lemma continuousOn_wdBound :
    ContinuousOn (fun r => dBound ‖wddL_rho r‖ ‖wdB r‖ ‖wdL_rho r‖ (eps0 (wBinv r)))
      (Set.Icc (0 : ℝ) 1) := by
  unfold dBound eps0
  have hc_ddL : Continuous (fun r : ℝ => ‖wddL_rho r‖) := by
    unfold wddL_rho; fun_prop
  have hc_dB : Continuous (fun r : ℝ => ‖wdB r‖) := by
    unfold wdB; exact continuous_const
  have hc_dL : Continuous (fun r : ℝ => ‖wdL_rho r‖) := by
    unfold wdL_rho; fun_prop
  have hc_Binv : Continuous (fun r : ℝ => ‖wBinv r‖) := continuous_wBinv.norm
  have hc_eps : Continuous (fun r : ℝ => ‖wBinv r‖⁻¹) :=
    hc_Binv.inv₀ (fun r => ne_of_gt (wBinv_norm_pos r))
  have hc_eps_ne : ∀ r : ℝ, ‖wBinv r‖⁻¹ ≠ 0 :=
    fun r => inv_ne_zero (ne_of_gt (wBinv_norm_pos r))
  have hc_all : Continuous (fun r : ℝ =>
      ‖wddL_rho r‖ / (‖wBinv r‖⁻¹) ^ 2 +
      3 * ‖wdB r‖ * ‖wdL_rho r‖ / (‖wBinv r‖⁻¹) ^ 3) := by
    refine Continuous.add ?_ ?_
    · exact hc_ddL.div (hc_eps.pow 2) (fun r => pow_ne_zero 2 (hc_eps_ne r))
    · exact ((continuous_const.mul hc_dB).mul hc_dL).div (hc_eps.pow 3)
        (fun r => pow_ne_zero 3 (hc_eps_ne r))
  exact hc_all.continuousOn

private lemma wIntegral_norm_pos :
    0 < ∫ r in (0 : ℝ)..(1 : ℝ), ‖wU r (ww r)‖ := by
  have hcontUw : Continuous (fun r => wU r (ww r)) :=
    continuous_wU.clm_apply continuous_ww
  have hlow : ∀ r ∈ Set.Icc (0 : ℝ) 1, (2 / 3 : ℝ) * Real.exp (-1) ≤ ‖wU r (ww r)‖ := by
    intro r hr
    have h3 : (wU r (ww r)).2.2 = -(2 / 3 : ℝ) * Real.exp (r - 1) := by
      simp [wU, ww_explicit]; ring
    have hle_norm : |(wU r (ww r)).2.2| ≤ ‖wU r (ww r)‖ := by
      rw [Prod.norm_def, Prod.norm_def]
      exact le_trans (le_max_right _ _) (le_max_right _ _)
    rw [h3, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3),
      abs_of_pos (Real.exp_pos _)] at hle_norm
    have hexp : Real.exp (-1) ≤ Real.exp (r - 1) :=
      Real.exp_le_exp.mpr (by linarith [hr.1])
    calc
      (2 / 3 : ℝ) * Real.exp (-1) ≤ (2 / 3 : ℝ) * Real.exp (r - 1) :=
        mul_le_mul_of_nonneg_left hexp (by norm_num)
      _ ≤ ‖wU r (ww r)‖ := hle_norm
  have hint_le :
      ∫ _ in (0 : ℝ)..(1 : ℝ), (2 / 3 : ℝ) * Real.exp (-1) ≤
        ∫ r in (0 : ℝ)..(1 : ℝ), ‖wU r (ww r)‖ :=
    intervalIntegral.integral_mono_on (by norm_num)
      intervalIntegrable_const
      (hcontUw.norm.intervalIntegrable 0 1)
      hlow
  have hconst :
      ∫ _ in (0 : ℝ)..(1 : ℝ), (2 / 3 : ℝ) * Real.exp (-1) = (2 / 3 : ℝ) * Real.exp (-1) := by
    simp
  have hpos : (0 : ℝ) < (2 / 3 : ℝ) * Real.exp (-1) :=
    mul_pos (by norm_num) (Real.exp_pos _)
  linarith

private lemma wErr_norm_pos :
    0 < ‖(1 / (1 : ℝ)) • (wBinv 1 (wdrho 1))
        - (1 / (1 : ℝ)) • (wU 0 (wBinv 0 (wdrho 0)))
        - (1 / (1 : ℝ)) • (∫ r in (0 : ℝ)..(1 : ℝ), wU r (ww r))‖ := by
  let err : E3 :=
    (1 / (1 : ℝ)) • (wBinv 1 (wdrho 1))
      - (1 / (1 : ℝ)) • (wU 0 (wBinv 0 (wdrho 0)))
      - (1 / (1 : ℝ)) • (∫ r in (0 : ℝ)..(1 : ℝ), wU r (ww r))
  let π₃ : E3 →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hcontUw : Continuous (fun r => wU r (ww r)) :=
    continuous_wU.clm_apply continuous_ww
  have hπ₃_int :
      π₃ (∫ r in (0 : ℝ)..(1 : ℝ), wU r (ww r)) =
        ∫ r in (0 : ℝ)..(1 : ℝ), π₃ (wU r (ww r)) :=
    (π₃.intervalIntegral_comp_comm (hcontUw.intervalIntegrable 0 1)).symm
  have hπ₃_integrand :
      (fun r : ℝ => π₃ (wU r (ww r))) = fun r : ℝ => -(2 / 3 : ℝ) * Real.exp (r - 1) := by
    funext r
    simp [π₃, wU, ww_explicit]
    ring
  have hπ₃_val :
      ∫ r in (0 : ℝ)..(1 : ℝ), π₃ (wU r (ww r)) = -(2 / 3 : ℝ) * (1 - Real.exp (-1)) := by
    rw [hπ₃_integrand]
    have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ => -(2 / 3 : ℝ) * Real.exp (x - 1))
          (-(2 / 3 : ℝ) * Real.exp (r - 1)) r := by
      intro r _
      have h1 : HasDerivAt (fun x : ℝ => x - 1) 1 r := by
        simpa using (hasDerivAt_id r).sub (hasDerivAt_const r (1 : ℝ))
      have h2 : HasDerivAt (fun x : ℝ => Real.exp (x - 1)) (Real.exp (r - 1)) r := by
        simpa using h1.exp
      exact h2.const_mul (-(2 / 3 : ℝ))
    have hint : IntervalIntegrable (fun r : ℝ => -(2 / 3 : ℝ) * Real.exp (r - 1))
        MeasureTheory.volume 0 1 := by
      refine Continuous.intervalIntegrable ?_ 0 1
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp [Real.exp_zero]
    ring
  have herr3 : π₃ err = -(1 / 3 : ℝ) - (1 / 3 : ℝ) * Real.exp (-1) := by
    have h1 : π₃ (wBinv 1 (wdrho 1)) = -1 := by
      simp [π₃, wBinv, wBinv₀, wBinv₁, wdrho, mkCLM3]
      norm_num
    have h2 : π₃ (wU 0 (wBinv 0 (wdrho 0))) = -(1 / 3 : ℝ) * Real.exp (-1) := by
      simp [π₃, wU, wBinv, wBinv₀, wBinv₁, wdrho, mkCLM3]
      ring
    simp only [err, map_sub, map_smul, smul_eq_mul, div_one, one_mul,
      h1, h2, hπ₃_int, hπ₃_val]
    ring
  have herr_ne : err ≠ 0 := by
    intro h0
    have : π₃ err = 0 := by rw [h0, map_zero]
    rw [herr3] at this
    have hexp : 0 < Real.exp (-1) := Real.exp_pos (-1)
    linarith
  exact norm_pos_iff.mpr herr_ne

/-- Non-vacuity theorem: exhibits a concrete 4D/3D driven damped qubit at an exact
2×2 Jordan-block Liouvillian Exceptional Point simultaneously inhabiting Parts A, B, and C. -/
theorem hypotheses_satisfiable : WitnessProp := by
  let err : E3 :=
    (1 / (1 : ℝ)) • (wBinv 1 (wdrho 1))
      - (1 / (1 : ℝ)) • (wU 0 (wBinv 0 (wdrho 0)))
      - (1 / (1 : ℝ)) • (∫ r in (0 : ℝ)..(1 : ℝ), wU r (ww r))
  refine ⟨wτ, wL, wdL, wLsharp, wddL₀, wρ, wdρ, wddρ₀, ww₀,
    wB, wdB, wBinv, wU, wdL_rho, wddL_rho, wdrho, ww, (1 : ℝ), (1 : ℝ), err, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u x; rfl
  · intro t x
    rw [wL_eq_B_sub, zero_smul, sub_zero]
  · intro t ⟨x, y, z⟩
    ext <;> simp [wdL, wLc₁, wLc₂, wLc₃, wdB, wB₁, mkCLM4, mkCLM3]
  · intro t x
    ext <;> simp [wLsharp, mkCLM4]
  · ext <;> simp [wdL, wLc₁, wLc₂, wLc₃, wρ, wr, wdL_rho, mkCLM4]
  · ext <;> simp [wddL₀, wLc₂, wρ, wr, wddL_rho, mkCLM4]
    norm_num
  · rfl
  · rfl
  · exact Filter.Eventually.of_forall fun t X => by rw [wL_eq_B_sub]; rfl
  · exact Filter.Eventually.of_forall fun t => by rw [wL_eq_B_sub]; simp [wρ]
  · exact Filter.Eventually.of_forall fun _ => rfl
  · exact Filter.Eventually.of_forall wL_Lsharp_id
  · exact Filter.Eventually.of_forall wLsharp_L_id
  · exact Filter.Eventually.of_forall fun t X => by
      have : wτ (wLsharp t X) = 0 := rfl
      rw [this, zero_smul]
  · exact Filter.Eventually.of_forall hasDerivAt_wL
  · exact hasDerivAt_wdL_zero
  · exact Filter.Eventually.of_forall hasDerivAt_wρ
  · exact hasDerivAt_wdρ_zero
  · exact hasDerivAt_wLsharp_dρ_zero
  · intro h
    have := congr_arg Prod.fst h
    norm_num [wρ] at this
  · intro h
    have := congr_arg (fun X : V4 => X.2.2.2) h
    norm_num [wdρ, wdrho] at this
  · intro h
    have := congr_arg (fun X : V4 => X.2.2.2) h
    norm_num [wddρ₀] at this
  · intro h
    have := congr_arg (fun X : V4 => X.2.2.2) h
    norm_num [ww₀, ww_explicit] at this
  · intro h
    have := congr_arg (fun f : E3 →L[ℝ] E3 => (f (0, (1, 0))).1) h
    simp [wB, wB₀, wB₁, mkCLM3] at this
  · exact wB_zero_jordan_sq
  · exact wBinv_zero_norm_gt
  · rw [eps0]
    have hinv := inv_strictAnti₀ (by norm_num : (0 : ℝ) < 1 / 3) wBinv_zero_norm_gt
    simpa using hinv
  · intro h
    have := congr_arg (fun f : E3 →L[ℝ] E3 => (f (0, (0, 1))).1) h
    simp [wB, wB₀, wB₁, wdB, mkCLM3] at this
  · intro h
    have := congr_arg (fun f : E3 →L[ℝ] E3 => (f (0, (0, 1))).1) h
    simp [wBinv, wBinv₀, wBinv₁, wdB, wB₁, mkCLM3] at this
  · rw [norm_pos_iff]
    intro h
    have := congr_arg (fun v : E3 => v.2.2) h
    simp [wBinv, wBinv₀, wBinv₁, wddL_rho, mkCLM3] at this
  · rw [norm_pos_iff]
    intro h
    have := congr_arg (fun v : E3 => v.2.1) h
    simp [wBinv, wBinv₀, wBinv₁, wdB, wB₁, wdrho, mkCLM3] at this
  · rw [norm_pos_iff]
    intro h
    have := congr_arg (fun v : E3 => v.2.1) h
    simp [wBinv, wBinv₀, wBinv₁, wdB, wB₁, wdrho, mkCLM3] at this
  · rw [norm_pos_iff]
    intro h
    have h' : ww 0 = 0 := h
    have := congr_arg (fun v : E3 => v.2.2) h'
    norm_num [ww_explicit] at this
  · norm_num
  · rfl
  · exact ⟨by norm_num, le_rfl⟩
  · rfl
  · intro r hr
    rw [wU_norm r]
    refine ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr ?_⟩
    linarith [hr.2]
  · rw [wU_norm 0]
    exact Real.exp_lt_one_iff.mpr (by norm_num)
  · intro r _; exact wBinv_comp_wB r
  · intro r _; exact wB_comp_wBinv r
  · intro r _; exact wdrho_eq_neg_Binv r
  · intro r _; rfl
  · exact (continuous_wU.clm_apply continuous_ww).continuousOn
  · exact continuousOn_wdBound
  · exact wIntegral_norm_pos
  · exact wErr_norm_pos

end Witness

end QIMP.PseudospectrumAdiabatic
