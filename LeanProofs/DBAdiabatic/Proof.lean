import LeanProofs.DBAdiabatic.Spec
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Formal Proof: Theorem `thm:db-adiabatic` (Exact Adiabatic Bounds under KMS Detailed Balance)

Proves `QIMP.DBAdiabatic.target_theorem : TargetProp` and
`QIMP.DBAdiabatic.hypotheses_satisfiable : WitnessProp` against the locked specification in
`cases/2026_02_db_adiabatic/Spec.lean`.
-/

namespace QIMP.DBAdiabatic

open intervalIntegral

/-- Part A: Exact first-order response bound and factor-of-3 Drazin-derivative `D_s` bound
in any real normed space `E`. -/
private lemma partA_drazin_bound : PartADrazinBound := by
  intro E _ _ Lsharp dL dL_rho ddL_rho drho lam_s hlam hLsharp hdrho
  have hlam_inv_nonneg : 0 ≤ 1 / lam_s := by positivity
  have h1 : ‖Lsharp drho‖ ≤ ‖dL_rho‖ / lam_s ^ 2 := by
    calc
      ‖Lsharp drho‖ ≤ ‖Lsharp‖ * ‖drho‖ := Lsharp.le_opNorm drho
      _ ≤ (1 / lam_s) * ((1 / lam_s) * ‖dL_rho‖) :=
        mul_le_mul hLsharp hdrho (norm_nonneg drho) hlam_inv_nonneg
      _ = ‖dL_rho‖ / lam_s ^ 2 := by ring
  refine ⟨h1, ?_⟩
  have ht1 : ‖Lsharp (Lsharp ddL_rho)‖ ≤ ‖ddL_rho‖ / lam_s ^ 2 := by
    have hinner : ‖Lsharp ddL_rho‖ ≤ (1 / lam_s) * ‖ddL_rho‖ :=
      (Lsharp.le_opNorm ddL_rho).trans
        (mul_le_mul_of_nonneg_right hLsharp (norm_nonneg ddL_rho))
    calc
      ‖Lsharp (Lsharp ddL_rho)‖ ≤ ‖Lsharp‖ * ‖Lsharp ddL_rho‖ := Lsharp.le_opNorm _
      _ ≤ (1 / lam_s) * ((1 / lam_s) * ‖ddL_rho‖) :=
        mul_le_mul hLsharp hinner (norm_nonneg _) hlam_inv_nonneg
      _ = ‖ddL_rho‖ / lam_s ^ 2 := by ring
  have ht2 : ‖Lsharp (Lsharp (dL drho))‖ ≤ ‖dL‖ * ‖dL_rho‖ / lam_s ^ 3 := by
    have hdL_drho : ‖dL drho‖ ≤ ‖dL‖ * ((1 / lam_s) * ‖dL_rho‖) :=
      (dL.le_opNorm drho).trans
        (mul_le_mul_of_nonneg_left hdrho (norm_nonneg dL))
    have hL_dL_drho : ‖Lsharp (dL drho)‖ ≤ (1 / lam_s) * (‖dL‖ * ((1 / lam_s) * ‖dL_rho‖)) :=
      (Lsharp.le_opNorm _).trans
        (mul_le_mul hLsharp hdL_drho (norm_nonneg _) hlam_inv_nonneg)
    calc
      ‖Lsharp (Lsharp (dL drho))‖ ≤ ‖Lsharp‖ * ‖Lsharp (dL drho)‖ := Lsharp.le_opNorm _
      _ ≤ (1 / lam_s) * ((1 / lam_s) * (‖dL‖ * ((1 / lam_s) * ‖dL_rho‖))) :=
        mul_le_mul hLsharp hL_dL_drho (norm_nonneg _) hlam_inv_nonneg
      _ = ‖dL‖ * ‖dL_rho‖ / lam_s ^ 3 := by ring
  have ht3 : ‖Lsharp (dL (Lsharp drho))‖ ≤ ‖dL‖ * ‖dL_rho‖ / lam_s ^ 3 := by
    have hdL_L_drho : ‖dL (Lsharp drho)‖ ≤ ‖dL‖ * (‖dL_rho‖ / lam_s ^ 2) :=
      (dL.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left h1 (norm_nonneg dL))
    calc
      ‖Lsharp (dL (Lsharp drho))‖ ≤ ‖Lsharp‖ * ‖dL (Lsharp drho)‖ := Lsharp.le_opNorm _
      _ ≤ (1 / lam_s) * (‖dL‖ * (‖dL_rho‖ / lam_s ^ 2)) :=
        mul_le_mul hLsharp hdL_L_drho (norm_nonneg _) hlam_inv_nonneg
      _ = ‖dL‖ * ‖dL_rho‖ / lam_s ^ 3 := by ring
  have h2smul : ‖(2 : ℝ) • Lsharp (Lsharp (dL drho))‖ = 2 * ‖Lsharp (Lsharp (dL drho))‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    ‖drazinDerivTerm Lsharp dL ddL_rho drho‖
        = ‖-(Lsharp (Lsharp ddL_rho)) - (2 : ℝ) • Lsharp (Lsharp (dL drho)) -
            Lsharp (dL (Lsharp drho))‖ := rfl
    _ ≤ ‖-(Lsharp (Lsharp ddL_rho)) - (2 : ℝ) • Lsharp (Lsharp (dL drho))‖ +
          ‖Lsharp (dL (Lsharp drho))‖ := norm_sub_le _ _
    _ ≤ (‖-(Lsharp (Lsharp ddL_rho))‖ + ‖(2 : ℝ) • Lsharp (Lsharp (dL drho))‖) +
          ‖Lsharp (dL (Lsharp drho))‖ :=
        add_le_add_right (norm_sub_le _ _) _
    _ = ‖Lsharp (Lsharp ddL_rho)‖ + 2 * ‖Lsharp (Lsharp (dL drho))‖ +
          ‖Lsharp (dL (Lsharp drho))‖ := by rw [norm_neg, h2smul]
    _ ≤ ‖ddL_rho‖ / lam_s ^ 2 + 2 * (‖dL‖ * ‖dL_rho‖ / lam_s ^ 3) +
          ‖dL‖ * ‖dL_rho‖ / lam_s ^ 3 := by linarith
    _ = dBound ‖ddL_rho‖ ‖dL‖ ‖dL_rho‖ lam_s := by unfold dBound; ring

/-- Part B: Differential Grönwall moving-norm contraction via integrating factor and the
Lagrange mean value theorem. -/
private lemma partB_gronwall_contraction : PartBGronwallContraction := by
  intro T lam_star h_star r s φ φ' hrs hcont _hnonneg hderiv hineq
  have h1 : φ s ≤ Real.exp (-2 * (T * lam_star - h_star) * (s - r)) * φ r := by
    rcases hrs.eq_or_lt with rfl | hlt
    · simp
    · set c : ℝ := 2 * (T * lam_star - h_star) with hc_def
      let ψ : ℝ → ℝ := fun u => Real.exp (c * (u - r)) * φ u
      let ψ' : ℝ → ℝ := fun u => Real.exp (c * (u - r)) * (c * φ u + φ' u)
      have hψ_cont : ContinuousOn ψ (Set.Icc r s) := by
        have hexp_cont : Continuous fun u : ℝ => Real.exp (c * (u - r)) :=
          Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))
        exact hexp_cont.continuousOn.mul hcont
      have hψ_deriv : ∀ u ∈ Set.Ioo r s, HasDerivAt ψ (ψ' u) u := by
        intro u hu
        have hlin : HasDerivAt (fun x : ℝ => c * (x - r)) c u := by
          simpa only [mul_one] using ((hasDerivAt_id u).sub_const r).const_mul c
        have hexp : HasDerivAt (fun x : ℝ => Real.exp (c * (x - r)))
            (Real.exp (c * (u - r)) * c) u := hlin.exp
        have hmul : HasDerivAt ψ
            (Real.exp (c * (u - r)) * c * φ u + Real.exp (c * (u - r)) * φ' u) u :=
          hexp.mul (hderiv u hu)
        convert hmul using 1
        dsimp only [ψ']
        ring
      obtain ⟨u, hu, hslope⟩ := exists_hasDerivAt_eq_slope ψ ψ' hlt hψ_cont hψ_deriv
      have hψ'_nonpos : ψ' u ≤ 0 := by
        dsimp only [ψ']
        have hbracket : c * φ u + φ' u ≤ 0 := by
          have := hineq u hu
          rw [hc_def]
          linarith
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) hbracket
      have hsr_pos : 0 < s - r := sub_pos.mpr hlt
      have hdiv_nonpos : (ψ s - ψ r) / (s - r) ≤ 0 := hslope ▸ hψ'_nonpos
      have hψ_le : ψ s ≤ ψ r := by
        have hsub : ψ s - ψ r ≤ 0 := by
          have := (div_le_iff₀ hsr_pos).mp hdiv_nonpos
          linarith
        linarith
      have hψr : ψ r = φ r := by
        simp [ψ]
      rw [hψr] at hψ_le
      have hmul_le := mul_le_mul_of_nonneg_left hψ_le (Real.exp_nonneg (-c * (s - r)))
      have hcancel : Real.exp (-c * (s - r)) * ψ s = φ s := by
        dsimp only [ψ]
        rw [← mul_assoc, ← Real.exp_add]
        have hzero : -c * (s - r) + c * (s - r) = 0 := by ring
        rw [hzero, Real.exp_zero, one_mul]
      rw [hcancel] at hmul_le
      have hexp_eq : -c * (s - r) = -2 * (T * lam_star - h_star) * (s - r) := by
        rw [hc_def]; ring
      rwa [hexp_eq] at hmul_le
  refine ⟨h1, ?_⟩
  have hsq : Real.sqrt (φ s) ≤
      Real.sqrt (Real.exp (-2 * (T * lam_star - h_star) * (s - r)) * φ r) :=
    Real.sqrt_le_sqrt h1
  have hexp_sq : Real.exp (-2 * (T * lam_star - h_star) * (s - r)) =
      Real.exp (-(T * lam_star - h_star) * (s - r)) *
        Real.exp (-(T * lam_star - h_star) * (s - r)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp_sq, Real.sqrt_mul (mul_self_nonneg _) (φ r),
    Real.sqrt_mul_self (Real.exp_nonneg _)] at hsq
  exact hsq

/-- Part C, Item 1: Unconditional `O(1/T)` adiabatic tracking bound on `[0, 1]`. -/
private lemma partC_item1 : PartCItem1 := by
  intro T s lam_s lam_0 dL_rho_s dL_rho_0 resp_s resp_0 err₁ g D
    hT hs _hlam_s _hlam_0 _hdL_s _hdL_0 hresp_s hresp_0 hg_cont hD_cont hgD herr
  have hsub : Set.Icc (0 : ℝ) s ⊆ Set.Icc (0 : ℝ) 1 :=
    Set.Icc_subset_Icc_right hs.2
  have hg_int : IntervalIntegrable g MeasureTheory.volume 0 s :=
    (hg_cont.mono hsub).intervalIntegrable_of_Icc hs.1
  have hD_int : IntervalIntegrable D MeasureTheory.volume 0 s :=
    (hD_cont.mono hsub).intervalIntegrable_of_Icc hs.1
  have hint_le : ∫ r in (0 : ℝ)..s, g r ≤ ∫ r in (0 : ℝ)..s, D r :=
    intervalIntegral.integral_mono_on hs.1 hg_int hD_int (fun r hr => (hgD r hr).2)
  have hsum_le :
      resp_s + resp_0 + ∫ r in (0 : ℝ)..s, g r ≤
        dL_rho_s / lam_s ^ 2 + dL_rho_0 / lam_0 ^ 2 + ∫ r in (0 : ℝ)..s, D r := by
    linarith
  exact herr.trans (mul_le_mul_of_nonneg_left hsum_le (by positivity))

/-- Exact evaluation of the exponential damping integral via FTC-2. -/
private lemma integral_exp_decay (D_star a s : ℝ) (ha : a ≠ 0) :
    ∫ r in (0 : ℝ)..s, D_star * Real.exp (-a * (s - r)) =
      D_star * ((1 - Real.exp (-a * s)) / a) := by
  let F : ℝ → ℝ := fun r => (D_star / a) * Real.exp (-a * (s - r))
  have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) s,
      HasDerivAt F (D_star * Real.exp (-a * (s - r))) r := by
    intro r _
    have h1 : HasDerivAt (fun x : ℝ => s - x) (-1) r :=
      (hasDerivAt_id r).const_sub s
    have h2 : HasDerivAt (fun x : ℝ => -a * (s - x)) a r := by
      convert h1.const_mul (-a) using 1
      ring
    have h3 : HasDerivAt (fun x : ℝ => Real.exp (-a * (s - x)))
        (Real.exp (-a * (s - r)) * a) r := h2.exp
    have h4 : HasDerivAt F ((D_star / a) * (Real.exp (-a * (s - r)) * a)) r :=
      h3.const_mul (D_star / a)
    convert h4 using 1
    field_simp [ha]
    ring
  have hint : IntervalIntegrable (fun r : ℝ => D_star * Real.exp (-a * (s - r)))
      MeasureTheory.volume 0 s := by
    have hcont : Continuous fun r : ℝ => D_star * Real.exp (-a * (s - r)) :=
      continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id)))
    exact hcont.intervalIntegrable 0 s
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  simp only [sub_self, mul_zero, Real.exp_zero, mul_one, sub_zero]
  ring

/-- Part C, Item 2 (Remainder): Exact integrated remainder bound and `2 * D_* / (T^2 * λ_*)`
threshold bound. -/
private lemma partC_item2_remainder : PartCItem2Remainder := by
  intro T lam_star h_star D_star s rem hT hlam hgap hD _hs hrem
  have ha_pos : 0 < T * lam_star - h_star := sub_pos.mpr hgap
  have hint_eq :
      ∫ r in (0 : ℝ)..s, D_star * Real.exp (-(T * lam_star - h_star) * (s - r)) =
        D_star * ((1 - Real.exp (-(T * lam_star - h_star) * s)) / (T * lam_star - h_star)) :=
    integral_exp_decay D_star (T * lam_star - h_star) s ha_pos.ne'
  have h1 :
      rem ≤ (D_star / T) *
        ((1 - Real.exp (-(T * lam_star - h_star) * s)) / (T * lam_star - h_star)) := by
    rw [hint_eq] at hrem
    calc
      rem ≤ (1 / T) *
            (D_star * ((1 - Real.exp (-(T * lam_star - h_star) * s)) / (T * lam_star - h_star))) :=
          hrem
      _ = (D_star / T) *
            ((1 - Real.exp (-(T * lam_star - h_star) * s)) / (T * lam_star - h_star)) := by
          ring
  refine ⟨h1, ?_⟩
  intro hthresh
  have hhalf : T * lam_star / 2 ≤ T * lam_star - h_star := by
    have hmax : h_star ≤ max h_star 0 := le_max_left h_star 0
    linarith
  have hhalf_pos : 0 < T * lam_star / 2 := by positivity
  have hnum_le : 1 - Real.exp (-(T * lam_star - h_star) * s) ≤ 1 := by
    linarith [Real.exp_pos (-(T * lam_star - h_star) * s)]
  have hfrac_le :
      (1 - Real.exp (-(T * lam_star - h_star) * s)) / (T * lam_star - h_star) ≤
        2 / (T * lam_star) := by
    calc
      (1 - Real.exp (-(T * lam_star - h_star) * s)) / (T * lam_star - h_star)
          ≤ 1 / (T * lam_star - h_star) :=
          (div_le_div_iff_of_pos_right ha_pos).mpr hnum_le
      _ ≤ 1 / (T * lam_star / 2) :=
          one_div_le_one_div_of_le hhalf_pos hhalf
      _ = 2 / (T * lam_star) := by
          field_simp [hT.ne', hlam.ne']
  calc
    rem ≤ (D_star / T) *
          ((1 - Real.exp (-(T * lam_star - h_star) * s)) / (T * lam_star - h_star)) := h1
    _ ≤ (D_star / T) * (2 / (T * lam_star)) :=
        mul_le_mul_of_nonneg_left hfrac_le (div_nonneg hD hT.le)
    _ = (2 * D_star) / (T ^ 2 * lam_star) := by
        field_simp [hT.ne', hlam.ne']
        ring

/-- Part C, Item 2 (Transient): Exponential decay of the initial-boundary transient term from
Part B on `[0, s]`, together with the half-gap rate bound under threshold. -/
private lemma partC_item2_transient : PartCItem2Transient := by
  intro T lam_star h_star s trans φ₀ φ₀' hT _hlam _hgap hs hcont hnonneg hderiv hineq htrans
  have hsqrt :
      Real.sqrt (φ₀ s) ≤ Real.exp (-(T * lam_star - h_star) * (s - 0)) * Real.sqrt (φ₀ 0) :=
    (partB_gronwall_contraction T lam_star h_star 0 s φ₀ φ₀' hs.1 hcont hnonneg hderiv hineq).2
  rw [sub_zero] at hsqrt
  have h1 : trans ≤ (Real.exp (-(T * lam_star - h_star) * s) / T) * Real.sqrt (φ₀ 0) := by
    calc
      trans ≤ (1 / T) * Real.sqrt (φ₀ s) := htrans
      _ ≤ (1 / T) * (Real.exp (-(T * lam_star - h_star) * s) * Real.sqrt (φ₀ 0)) :=
          mul_le_mul_of_nonneg_left hsqrt (by positivity)
      _ = (Real.exp (-(T * lam_star - h_star) * s) / T) * Real.sqrt (φ₀ 0) := by ring
  refine ⟨h1, ?_⟩
  intro hthresh
  have hexp_arg : -(T * lam_star - h_star) * s ≤ -lam_star * T * s / 2 := by
    have hmax : h_star ≤ max h_star 0 := le_max_left h_star 0
    have hrate : -(T * lam_star - h_star) ≤ -(T * lam_star / 2) := by linarith
    calc
      -(T * lam_star - h_star) * s ≤ -(T * lam_star / 2) * s :=
        mul_le_mul_of_nonneg_right hrate hs.1
      _ = -lam_star * T * s / 2 := by ring
  have hexp_le :
      Real.exp (-(T * lam_star - h_star) * s) ≤ Real.exp (-lam_star * T * s / 2) :=
    Real.exp_le_exp.mpr hexp_arg
  have hdiv_le :
      Real.exp (-(T * lam_star - h_star) * s) / T ≤ Real.exp (-lam_star * T * s / 2) / T :=
    (div_le_div_iff_of_pos_right hT).mpr hexp_le
  exact h1.trans (mul_le_mul_of_nonneg_right hdiv_le (Real.sqrt_nonneg _))

/-- Part C, Eq. `eq:dbDrivenRelaxation`: Pointwise comparison against half-gap exponential
decay whenever `T * lam_star ≥ 2 * max h_star 0`. -/
private lemma partC_driven_relaxation : PartCDrivenRelaxation := by
  intro T lam_star h_star D_star r s _hT _hlam hthresh hD _hr hrs _hs
  have hexp_arg : -(T * lam_star - h_star) * (s - r) ≤ -lam_star * T * (s - r) / 2 := by
    have hmax : h_star ≤ max h_star 0 := le_max_left h_star 0
    have hrate : -(T * lam_star - h_star) ≤ -(T * lam_star / 2) := by linarith
    calc
      -(T * lam_star - h_star) * (s - r) ≤ -(T * lam_star / 2) * (s - r) :=
        mul_le_mul_of_nonneg_right hrate (sub_nonneg.mpr hrs)
      _ = -lam_star * T * (s - r) / 2 := by ring
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg) hD

/-- Main theorem combining Parts A, B, and C of Theorem `thm:db-adiabatic`. -/
theorem target_theorem : TargetProp :=
  ⟨partA_drazin_bound,
   partB_gronwall_contraction,
   partC_item1,
   partC_item2_remainder,
   partC_item2_transient,
   partC_driven_relaxation⟩

/-- Non-vacuity witness simultaneously inhabiting all hypotheses of Parts A, B, and C with
`h_* > 0`, non-commuting 2D operators `Lsharp, dL` on `ℝ × ℝ`, strictly positive Drazin terms,
exact moving-norm exponential solution `φ`, and strictly positive `err₁, rem, trans`. -/
theorem hypotheses_satisfiable : WitnessProp := by
  let T : ℝ := 2
  let lam_star : ℝ := 1
  let h_star : ℝ := 1
  let Lsharp : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((1 / 2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
  let dL : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)
  let dL_rho : ℝ × ℝ := (1, 1)
  let ddL_rho : ℝ × ℝ := (-1, 0)
  let drho : ℝ × ℝ := -Lsharp dL_rho
  let D_star : ℝ := dBound ‖ddL_rho‖ ‖dL‖ ‖dL_rho‖ lam_star
  let r : ℝ := 0
  let s : ℝ := 1
  let φ : ℝ → ℝ := fun u => Real.exp (-2 * (T * lam_star - h_star) * (u - r))
  let φ' : ℝ → ℝ :=
    fun u => -2 * (T * lam_star - h_star) * Real.exp (-2 * (T * lam_star - h_star) * (u - r))
  let g : ℝ → ℝ := fun _ => 1
  let D : ℝ → ℝ := fun _ => 1
  let err₁ : ℝ := (1 / T) * (‖Lsharp drho‖ + ‖Lsharp drho‖ + ∫ u in (0 : ℝ)..s, g u)
  let rem : ℝ :=
    (1 / T) * ∫ u in (0 : ℝ)..s, D_star * Real.exp (-(T * lam_star - h_star) * (s - u))
  let trans : ℝ := (1 / T) * Real.sqrt (φ s)
  have hT_pos : 0 < T := by dsimp only [T]; norm_num
  have hlam_pos : 0 < lam_star := by dsimp only [lam_star]; norm_num
  have hh_pos : 0 < h_star := by dsimp only [h_star]; norm_num
  have hgap : h_star < T * lam_star := by dsimp only [T, lam_star, h_star]; norm_num
  have hthresh : 2 * max h_star 0 ≤ T * lam_star := by
    dsimp only [T, lam_star, h_star]
    rw [max_eq_left (by norm_num : (0 : ℝ) ≤ 1)]
  have hs_mem : s ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp only [s]
    exact ⟨by norm_num, by norm_num⟩
  have hLsharp_apply : ∀ p : ℝ × ℝ, Lsharp p = (p.1, (1 / 2 : ℝ) * p.2) := by
    intro p
    simp [Lsharp]
  have hdL_apply : ∀ p : ℝ × ℝ, dL p = (p.2, p.1) := by
    intro p
    simp [dL]
  have hLsharp_norm : ‖Lsharp‖ ≤ 1 / lam_star := by
    have hnorm : ‖Lsharp‖ = 1 := by
      dsimp only [Lsharp]
      rw [ContinuousLinearMap.opNorm_prod, Prod.norm_def, ContinuousLinearMap.norm_fst,
        norm_smul, ContinuousLinearMap.norm_snd, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), max_eq_left (by norm_num)]
    rw [hnorm]
    dsimp only [lam_star]
    norm_num
  have hLsharp_ne : Lsharp ≠ 0 := by
    intro h
    have h1 := congrArg (fun f : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) => (f (1, 0)).1) h
    dsimp only at h1
    rw [hLsharp_apply] at h1
    simp at h1
  have hdL_ne : dL ≠ 0 := by
    intro h
    have h1 := congrArg (fun f : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) => (f (1, 0)).2) h
    dsimp only at h1
    rw [hdL_apply] at h1
    simp at h1
  have hnoncomm : Lsharp.comp dL ≠ dL.comp Lsharp := by
    intro h
    have h1 : (Lsharp (dL (1, 0))).2 = (dL (Lsharp (1, 0))).2 :=
      congrArg (fun f : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) => (f (1, 0)).2) h
    simp only [hLsharp_apply, hdL_apply] at h1
    norm_num at h1
  have hdrho_norm : ‖drho‖ ≤ (1 / lam_star) * ‖dL_rho‖ := by
    dsimp only [drho]
    rw [norm_neg]
    exact (Lsharp.le_opNorm dL_rho).trans
      (mul_le_mul_of_nonneg_right hLsharp_norm (norm_nonneg dL_rho))
  have hdrho_val : drho = ((-1 : ℝ), -(1 / 2 : ℝ)) := by
    apply Prod.ext <;>
      (simp only [drho, dL_rho, hLsharp_apply, Prod.fst_neg, Prod.snd_neg] <;> norm_num)
  have hv1 : Lsharp (Lsharp ddL_rho) = ((-1 : ℝ), (0 : ℝ)) := by
    apply Prod.ext <;> (simp only [ddL_rho, hLsharp_apply] <;> norm_num)
  have hv2 : (2 : ℝ) • Lsharp (Lsharp (dL drho)) = ((-1 : ℝ), -(1 / 2 : ℝ)) := by
    rw [hdrho_val]
    apply Prod.ext <;>
      (simp only [hLsharp_apply, hdL_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> norm_num)
  have hv3 : Lsharp (dL (Lsharp drho)) = (-(1 / 4 : ℝ), -(1 / 2 : ℝ)) := by
    rw [hdrho_val]
    apply Prod.ext <;> (simp only [hLsharp_apply, hdL_apply] <;> norm_num)
  have hv_sum : drazinDerivTerm Lsharp dL ddL_rho drho = ((9 / 4 : ℝ), (1 : ℝ)) := by
    unfold drazinDerivTerm
    rw [hv1, hv2, hv3]
    apply Prod.ext <;>
      (simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg] <;> norm_num)
  have hddL_pos : 0 < ‖ddL_rho‖ := by
    rw [norm_pos_iff]
    intro h
    have h1 := congrArg Prod.fst h
    simp only [ddL_rho, Prod.fst_zero] at h1
    norm_num at h1
  have hD_star_pos : 0 < D_star := by
    dsimp only [D_star, dBound]
    have h1 : 0 < ‖ddL_rho‖ / lam_star ^ 2 := by positivity
    have h2 : 0 ≤ 3 * ‖dL‖ * ‖dL_rho‖ / lam_star ^ 3 := by positivity
    linarith
  have hterm1_pos : 0 < ‖Lsharp (Lsharp ddL_rho)‖ := by
    rw [hv1, norm_pos_iff]
    intro h
    have h1 := congrArg Prod.fst h
    simp only [Prod.fst_zero] at h1
    norm_num at h1
  have hterm2_pos : 0 < ‖(2 : ℝ) • Lsharp (Lsharp (dL drho))‖ := by
    rw [hv2, norm_pos_iff]
    intro h
    have h1 := congrArg Prod.fst h
    simp only [Prod.fst_zero] at h1
    norm_num at h1
  have hterm3_pos : 0 < ‖Lsharp (dL (Lsharp drho))‖ := by
    rw [hv3, norm_pos_iff]
    intro h
    have h1 := congrArg Prod.fst h
    simp only [Prod.fst_zero] at h1
    norm_num at h1
  have hterm_sum_pos : 0 < ‖drazinDerivTerm Lsharp dL ddL_rho drho‖ := by
    rw [hv_sum, norm_pos_iff]
    intro h
    have h1 := congrArg Prod.fst h
    simp only [Prod.fst_zero] at h1
    norm_num at h1
  have hφ_cont : ContinuousOn φ (Set.Icc r s) :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
  have hφ_deriv : ∀ u ∈ Set.Ioo r s, HasDerivAt φ (φ' u) u := by
    intro u _
    have hlin : HasDerivAt (fun x : ℝ => -2 * (T * lam_star - h_star) * (x - r))
        (-2 * (T * lam_star - h_star)) u := by
      simpa only [mul_one] using
        ((hasDerivAt_id u).sub_const r).const_mul (-2 * (T * lam_star - h_star))
    convert hlin.exp using 1
    dsimp only [φ']
    ring
  have hLdrho_bound : ‖Lsharp drho‖ ≤ ‖dL_rho‖ / lam_star ^ 2 :=
    (partA_drazin_bound (ℝ × ℝ) Lsharp dL dL_rho ddL_rho drho lam_star
      hlam_pos hLsharp_norm hdrho_norm).1
  have hg_int_eq : ∫ u in (0 : ℝ)..s, g u = 1 := by
    dsimp only [g, s]
    rw [intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  have herr_pos : 0 < err₁ := by
    dsimp only [err₁]
    rw [hg_int_eq]
    have hnorm_nn : 0 ≤ ‖Lsharp drho‖ := norm_nonneg _
    have hsum_pos : 0 < ‖Lsharp drho‖ + ‖Lsharp drho‖ + 1 := by linarith
    positivity
  have hrem_pos : 0 < rem := by
    dsimp only [rem]
    have ha_pos : 0 < T * lam_star - h_star := sub_pos.mpr hgap
    rw [integral_exp_decay D_star (T * lam_star - h_star) s ha_pos.ne']
    have hexp_lt : Real.exp (-(T * lam_star - h_star) * s) < 1 := by
      rw [← Real.exp_zero]
      apply Real.exp_lt_exp.mpr
      dsimp only [T, lam_star, h_star, s]
      norm_num
    have hsub_pos : 0 < 1 - Real.exp (-(T * lam_star - h_star) * s) := sub_pos.mpr hexp_lt
    positivity
  have htrans_pos : 0 < trans := by
    dsimp only [trans, φ]
    exact mul_pos (by positivity) (Real.sqrt_pos.mpr (Real.exp_pos _))
  exact ⟨T, lam_star, h_star, D_star, r, s, err₁, rem, trans,
    Lsharp, dL, dL_rho, ddL_rho, drho, φ, φ', g, D,
    hT_pos, hlam_pos, hh_pos, hgap, hthresh, hD_star_pos, rfl, rfl, rfl, hs_mem,
    hLsharp_ne, hdL_ne, hnoncomm, hLsharp_norm, rfl, hdrho_norm,
    hterm1_pos, hterm2_pos, hterm3_pos, hterm_sum_pos,
    fun _ => rfl, hφ_cont, fun _ _ => Real.exp_nonneg _, hφ_deriv, fun _ _ => le_rfl,
    continuousOn_const, continuousOn_const, fun _ _ => ⟨by dsimp only [g]; norm_num, le_rfl⟩,
    hLdrho_bound, herr_pos, le_rfl, hrem_pos, le_rfl, htrans_pos, le_rfl⟩

end QIMP.DBAdiabatic
