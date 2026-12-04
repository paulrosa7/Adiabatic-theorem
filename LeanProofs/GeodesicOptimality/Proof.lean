import LeanProofs.GeodesicOptimality.Spec
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Formal Proof: Theorem `thm:geodesic-optimality` (Geodesic Optimality of Adiabatic Preparation)

Proves `QIMP.GeodesicOptimality.target_theorem : TargetProp` and
`QIMP.GeodesicOptimality.hypotheses_satisfiable : WitnessProp` against the locked specification in
`cases/2026_03_geodesic_optimality/Spec.lean`.
-/

namespace QIMP.GeodesicOptimality

open intervalIntegral

/-- If `|f T - L| ≤ C / T` for all sufficiently large `T ≥ T₀ > 0`, then `f T → L` as `T → ∞`. -/
private lemma tendsto_of_abs_sub_le_div {f : ℝ → ℝ} {L C T₀ : ℝ}
    (hT₀ : 0 < T₀) (hbound : ∀ T : ℝ, T₀ ≤ T → |f T - L| ≤ C / T) :
    Filter.Tendsto f Filter.atTop (nhds L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨max T₀ (C / ε + 1), fun T hT => ?_⟩
  have hT_ge : T₀ ≤ T := (le_max_left _ _).trans hT
  have hT_pos : 0 < T := hT₀.trans_le hT_ge
  have hT_big : C / ε < T := by
    have h1 : C / ε + 1 ≤ T := (le_max_right _ _).trans hT
    linarith
  have hC_lt : C < T * ε := (div_lt_iff₀ hε).mp hT_big
  have hdiv_lt : C / T < ε := (div_lt_iff₀ hT_pos).mpr (by rw [mul_comm]; exact hC_lt)
  rw [Real.dist_eq]
  exact (hbound T hT_ge).trans_lt hdiv_lt

/-- Elementary exponential decay bound `exp (-x) ≤ 1 / x` for `x > 0`, from `x + 1 ≤ exp x`. -/
private lemma exp_neg_le_inv {x : ℝ} (hx : 0 < x) : Real.exp (-x) ≤ 1 / x := by
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le hx (by linarith [Real.add_one_le_exp x])

/-- For any `α > 0`, `∫ s in 0..1, exp (-α * s) ≤ 1 / α`, evaluated explicitly via FTC-2. -/
private lemma integral_exp_neg_mul_le {α : ℝ} (hα : 0 < α) :
    ∫ s in (0 : ℝ)..1, Real.exp (-α * s) ≤ 1 / α := by
  let F : ℝ → ℝ := fun s => -(1 / α) * Real.exp (-α * s)
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (Real.exp (-α * s)) s := by
    intro s _
    have h1 : HasDerivAt (fun x : ℝ => -α * x) (-α) s := by
      simpa only [mul_one] using (hasDerivAt_id s).const_mul (-α)
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-α * x)) (Real.exp (-α * s) * (-α)) s := h1.exp
    have h3 : HasDerivAt F (-(1 / α) * (Real.exp (-α * s) * (-α))) s := h2.const_mul (-(1 / α))
    convert h3 using 1
    field_simp [hα.ne']
  have hint : IntervalIntegrable (fun s : ℝ => Real.exp (-α * s)) MeasureTheory.volume 0 1 :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  simp only [mul_one, mul_zero, Real.exp_zero]
  rw [neg_mul]
  have hnonneg : 0 ≤ (1 / α) * Real.exp (-α) := by positivity
  linarith

/-- Integral bound on the pointwise error envelope
`η(s) = exp (-(T * λ_* / 2) * s) * initNorm + 2 * D_* / (T * λ_*)` over `[0, 1]`. -/
private lemma integral_eta_le {T lam_star D_star initNorm : ℝ}
    (hT_pos : 0 < T) (hlam : 0 < lam_star) (hinit : 0 ≤ initNorm) :
    ∫ s in (0 : ℝ)..1,
        (Real.exp (-(T * lam_star / 2) * s) * initNorm + 2 * D_star / (T * lam_star)) ≤
      ((2 * initNorm + 2 * D_star) / lam_star) / T := by
  have hexp_int :
      IntervalIntegrable (fun s : ℝ => Real.exp (-(T * lam_star / 2) * s) * initNorm)
        MeasureTheory.volume 0 1 :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      continuous_const).intervalIntegrable 0 1
  have hα_pos : 0 < T * lam_star / 2 := by positivity
  have hint_exp :
      ∫ s in (0 : ℝ)..1, Real.exp (-(T * lam_star / 2) * s) ≤ 1 / (T * lam_star / 2) :=
    integral_exp_neg_mul_le hα_pos
  rw [intervalIntegral.integral_add hexp_int intervalIntegrable_const,
      intervalIntegral.integral_mul_const,
      intervalIntegral.integral_const, smul_eq_mul]
  have hmul_le :
      (∫ s in (0 : ℝ)..1, Real.exp (-(T * lam_star / 2) * s)) * initNorm ≤
        (1 / (T * lam_star / 2)) * initNorm :=
    mul_le_mul_of_nonneg_right hint_exp hinit
  have heq :
      (1 / (T * lam_star / 2)) * initNorm + (1 - 0) * (2 * D_star / (T * lam_star)) =
        ((2 * initNorm + 2 * D_star) / lam_star) / T := by
    ring
  linarith

/-- A continuous real function on a nonempty closed interval `[δ, 1]` has a bounded-above,
nonempty image whose supremum is attained at some point `x ∈ [δ, 1]`. -/
private lemma exists_sSup_image_Icc {f : ℝ → ℝ} {δ : ℝ} (hδ : δ ≤ 1)
    (hf : ContinuousOn f (Set.Icc δ 1)) :
    BddAbove (f '' Set.Icc δ 1) ∧
    (f '' Set.Icc δ 1).Nonempty ∧
    ∃ x ∈ Set.Icc δ 1, f x = sSup (f '' Set.Icc δ 1) ∧
      ∀ y ∈ Set.Icc δ 1, f y ≤ sSup (f '' Set.Icc δ 1) := by
  have hne : (Set.Icc δ 1).Nonempty := ⟨1, hδ, le_rfl⟩
  obtain ⟨x, hx_mem, hx_max⟩ := isCompact_Icc.exists_isMaxOn hne hf
  have hle : ∀ y ∈ Set.Icc δ 1, f y ≤ f x := isMaxOn_iff.mp hx_max
  have hbdd : BddAbove (f '' Set.Icc δ 1) :=
    ⟨f x, by rintro _ ⟨y, hy, rfl⟩; exact hle y hy⟩
  have hne_img : (f '' Set.Icc δ 1).Nonempty := hne.image f
  have hsup_eq : sSup (f '' Set.Icc δ 1) = f x :=
    le_antisymm
      (csSup_le hne_img (by rintro _ ⟨y, hy, rfl⟩; exact hle y hy))
      (le_csSup hbdd ⟨x, hx_mem, rfl⟩)
  exact ⟨hbdd, hne_img, x, hx_mem, hsup_eq.symm, fun y hy => hsup_eq.symm ▸ hle y hy⟩

/-- Pointwise uniform approximation on `[δ, 1]` bounds the difference of suprema. -/
private lemma abs_sSup_image_Icc_sub_le {f g : ℝ → ℝ} {δ ε : ℝ} (hδ : δ ≤ 1)
    (hf : ContinuousOn f (Set.Icc δ 1)) (hg : ContinuousOn g (Set.Icc δ 1))
    (hdiff : ∀ s ∈ Set.Icc δ 1, |f s - g s| ≤ ε) :
    |sSup (f '' Set.Icc δ 1) - sSup (g '' Set.Icc δ 1)| ≤ ε := by
  obtain ⟨_, _, xf, hxf_mem, hxf_eq, hxf_le⟩ := exists_sSup_image_Icc hδ hf
  obtain ⟨_, _, xg, hxg_mem, hxg_eq, hxg_le⟩ := exists_sSup_image_Icc hδ hg
  have h1 : sSup (f '' Set.Icc δ 1) - sSup (g '' Set.Icc δ 1) ≤ ε := by
    have hfx : f xf - g xf ≤ ε := (le_abs_self _).trans (hdiff xf hxf_mem)
    have hgx : g xf ≤ sSup (g '' Set.Icc δ 1) := hxg_le xf hxf_mem
    linarith
  have h2 : -(sSup (f '' Set.Icc δ 1) - sSup (g '' Set.Icc δ 1)) ≤ ε := by
    have hgx : -(f xg - g xg) ≤ ε := (neg_le_abs _).trans (hdiff xg hxg_mem)
    have hfx : f xg ≤ sSup (f '' Set.Icc δ 1) := hxf_le xg hxg_mem
    linarith
  exact abs_le.mpr ⟨by linarith, h1⟩

/-- A continuous non-negative function on `[0, 1]` with zero integral vanishes identically on
`[0, 1]`. -/
private lemma eq_zero_of_integral_eq_zero_of_continuousOn_nonneg {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (hf_nn : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f s)
    (hint : ∫ s in (0 : ℝ)..1, f s = 0) :
    ∀ s ∈ Set.Icc (0 : ℝ) 1, f s = 0 := by
  intro s hs
  by_contra hne
  have hpos : 0 < f s := lt_of_le_of_ne (hf_nn s hs) (Ne.symm hne)
  have hint_pos : 0 < ∫ x in (0 : ℝ)..1, f x :=
    intervalIntegral.integral_pos (by norm_num : (0 : ℝ) < 1) hf_cont
      (fun x hx => hf_nn x (Set.Ioc_subset_Icc_self hx)) ⟨s, hs, hpos⟩
  linarith

/-- Part 1: Exact `L¹` limit `∫₀¹ a(T, s) ds → length b` as `T → ∞`, without assuming
`initNorm = 0`. -/
private lemma part1_l1_limit : Part1_L1Limit := by
  intro b a lam_star D_star initNorm T_thresh hhyp
  rcases hhyp with ⟨hlam, _hD, hinit, hT_thresh, hb_cont, _hb_nn, ha_hyp⟩
  have hb_int : IntervalIntegrable b MeasureTheory.volume 0 1 :=
    hb_cont.intervalIntegrable_of_Icc (by norm_num)
  let C : ℝ := (2 * initNorm + 2 * D_star) / lam_star
  let T₀ : ℝ := T_thresh + 1
  have hT₀_pos : 0 < T₀ := by dsimp only [T₀]; linarith
  refine tendsto_of_abs_sub_le_div hT₀_pos (C := C) fun T hT => ?_
  have hT_gt : T > T_thresh := by dsimp only [T₀] at hT; linarith
  have hT_pos : 0 < T := hT₀_pos.trans_le hT
  obtain ⟨ha_cont, ha_pt⟩ := ha_hyp T hT_gt
  have ha_int : IntervalIntegrable (a T) MeasureTheory.volume 0 1 :=
    ha_cont.intervalIntegrable_of_Icc (by norm_num)
  let η : ℝ → ℝ :=
    fun s => Real.exp (-(T * lam_star / 2) * s) * initNorm + 2 * D_star / (T * lam_star)
  have hexp_int :
      IntervalIntegrable (fun s : ℝ => Real.exp (-(T * lam_star / 2) * s) * initNorm)
        MeasureTheory.volume 0 1 :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      continuous_const).intervalIntegrable 0 1
  have hη_int : IntervalIntegrable η MeasureTheory.volume 0 1 :=
    hexp_int.add intervalIntegrable_const
  have hpt_le : ∀ s ∈ Set.Icc (0 : ℝ) 1, |a T s - b s| ≤ η s := by
    intro s hs
    have h := (ha_pt s hs).2
    have harg : -T * lam_star * s / 2 = -(T * lam_star / 2) * s := by ring
    dsimp only [η]
    rwa [harg] at h
  calc
    |(∫ s in (0 : ℝ)..1, a T s) - length b|
        = |∫ s in (0 : ℝ)..1, (a T s - b s)| := by
          unfold length
          rw [← intervalIntegral.integral_sub ha_int hb_int]
    _ ≤ ∫ s in (0 : ℝ)..1, |a T s - b s| :=
          intervalIntegral.abs_integral_le_integral_abs (by norm_num)
    _ ≤ ∫ s in (0 : ℝ)..1, η s :=
          intervalIntegral.integral_mono_on (by norm_num) (ha_int.sub hb_int).abs hη_int hpt_le
    _ ≤ C / T := integral_eta_le hT_pos hlam hinit

/-- Part 2: Exact `L²` limit `∫₀¹ a(T, s)² ds → action b` as `T → ∞`, without assuming
`initNorm = 0`. -/
private lemma part2_l2_limit : Part2_L2Limit := by
  intro b a lam_star D_star initNorm T_thresh hhyp
  rcases hhyp with ⟨hlam, _hD, hinit, hT_thresh, hb_cont, hb_nn, ha_hyp⟩
  obtain ⟨_, _, xB, hxB_mem, hxB_eq, hB_ge⟩ :=
    exists_sSup_image_Icc (by norm_num : (0 : ℝ) ≤ 1) hb_cont
  let B : ℝ := sSup (b '' Set.Icc (0 : ℝ) 1)
  have hB_nn : 0 ≤ B := by
    dsimp only [B]
    rw [← hxB_eq]
    exact hb_nn xB hxB_mem
  have hb2_int : IntervalIntegrable (fun s : ℝ => (b s) ^ 2) MeasureTheory.volume 0 1 :=
    (hb_cont.pow 2).intervalIntegrable_of_Icc (by norm_num)
  let C : ℝ :=
    2 * B * ((2 * initNorm + 2 * D_star) / lam_star) +
      2 * initNorm ^ 2 / lam_star +
      8 * D_star ^ 2 / lam_star ^ 2
  let T₀ : ℝ := T_thresh + 1
  have hT₀_pos : 0 < T₀ := by dsimp only [T₀]; linarith
  refine tendsto_of_abs_sub_le_div hT₀_pos (C := C) fun T hT => ?_
  have hT_gt : T > T_thresh := by dsimp only [T₀] at hT; linarith
  have hT_ge_one : 1 ≤ T := by dsimp only [T₀] at hT; linarith
  have hT_pos : 0 < T := hT₀_pos.trans_le hT
  obtain ⟨ha_cont, ha_pt⟩ := ha_hyp T hT_gt
  have ha2_int : IntervalIntegrable (fun s : ℝ => (a T s) ^ 2) MeasureTheory.volume 0 1 :=
    (ha_cont.pow 2).intervalIntegrable_of_Icc (by norm_num)
  let η : ℝ → ℝ :=
    fun s => Real.exp (-(T * lam_star / 2) * s) * initNorm + 2 * D_star / (T * lam_star)
  let g₁ : ℝ → ℝ := fun s => 2 * B * η s
  let g₂ : ℝ → ℝ := fun s => 2 * initNorm ^ 2 * Real.exp (-(T * lam_star) * s)
  let c₃ : ℝ := 2 * (2 * D_star / (T * lam_star)) ^ 2
  have hexp1_int :
      IntervalIntegrable (fun s : ℝ => Real.exp (-(T * lam_star / 2) * s) * initNorm)
        MeasureTheory.volume 0 1 :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      continuous_const).intervalIntegrable 0 1
  have hη_int : IntervalIntegrable η MeasureTheory.volume 0 1 :=
    hexp1_int.add intervalIntegrable_const
  have hg₁_int : IntervalIntegrable g₁ MeasureTheory.volume 0 1 :=
    hη_int.const_mul (2 * B)
  have hexp2_int :
      IntervalIntegrable (fun s : ℝ => Real.exp (-(T * lam_star) * s))
        MeasureTheory.volume 0 1 :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  have hg₂_int : IntervalIntegrable g₂ MeasureTheory.volume 0 1 :=
    hexp2_int.const_mul (2 * initNorm ^ 2)
  have hg_int :
      IntervalIntegrable (fun s : ℝ => g₁ s + (g₂ s + c₃)) MeasureTheory.volume 0 1 :=
    hg₁_int.add (hg₂_int.add intervalIntegrable_const)
  have hpt_le : ∀ s ∈ Set.Icc (0 : ℝ) 1, |(a T s) ^ 2 - (b s) ^ 2| ≤ g₁ s + (g₂ s + c₃) := by
    intro s hs
    obtain ⟨ha_nn, hdiff⟩ := ha_pt s hs
    have harg : -T * lam_star * s / 2 = -(T * lam_star / 2) * s := by ring
    rw [harg] at hdiff
    have hdiff_η : |a T s - b s| ≤ η s := hdiff
    have hη_nn : 0 ≤ η s := (abs_nonneg _).trans hdiff_η
    have hsum_nn : 0 ≤ a T s + b s := add_nonneg ha_nn (hb_nn s hs)
    have hsum_le : a T s + b s ≤ 2 * B + η s := by
      have h1 : a T s - b s ≤ |a T s - b s| := le_abs_self _
      have h2 : b s ≤ B := hB_ge s hs
      linarith
    have hsq_diff : |(a T s) ^ 2 - (b s) ^ 2| = |a T s - b s| * (a T s + b s) := by
      have hfac : (a T s) ^ 2 - (b s) ^ 2 = (a T s - b s) * (a T s + b s) := by ring
      rw [hfac, abs_mul, abs_of_nonneg hsum_nn]
    have hstep1 : |(a T s) ^ 2 - (b s) ^ 2| ≤ 2 * B * η s + (η s) ^ 2 := by
      rw [hsq_diff]
      calc
        |a T s - b s| * (a T s + b s) ≤ η s * (2 * B + η s) :=
          mul_le_mul hdiff_η hsum_le hsum_nn hη_nn
        _ = 2 * B * η s + (η s) ^ 2 := by ring
    have hη_sq : (η s) ^ 2 ≤ g₂ s + c₃ := by
      dsimp only [η, g₂, c₃]
      have h2sq :
          (Real.exp (-(T * lam_star / 2) * s) * initNorm + 2 * D_star / (T * lam_star)) ^ 2 ≤
            2 * (Real.exp (-(T * lam_star / 2) * s) * initNorm) ^ 2 +
              2 * (2 * D_star / (T * lam_star)) ^ 2 := by
        nlinarith [sq_nonneg (Real.exp (-(T * lam_star / 2) * s) * initNorm -
          2 * D_star / (T * lam_star))]
      have hexp_sq :
          (Real.exp (-(T * lam_star / 2) * s)) ^ 2 = Real.exp (-(T * lam_star) * s) := by
        rw [sq, ← Real.exp_add]
        congr 1
        ring
      have hterm :
          2 * (Real.exp (-(T * lam_star / 2) * s) * initNorm) ^ 2 =
            2 * initNorm ^ 2 * Real.exp (-(T * lam_star) * s) := by
        rw [mul_pow, hexp_sq]
        ring
      linarith
    dsimp only [g₁]
    linarith
  have hint_g₁ :
      ∫ s in (0 : ℝ)..1, g₁ s ≤ (2 * B * ((2 * initNorm + 2 * D_star) / lam_star)) / T := by
    dsimp only [g₁]
    rw [intervalIntegral.integral_const_mul]
    calc
      2 * B * ∫ s in (0 : ℝ)..1, η s
          ≤ 2 * B * (((2 * initNorm + 2 * D_star) / lam_star) / T) :=
        mul_le_mul_of_nonneg_left (integral_eta_le hT_pos hlam hinit) (by positivity)
      _ = (2 * B * ((2 * initNorm + 2 * D_star) / lam_star)) / T := by ring
  have hint_g₂ :
      ∫ s in (0 : ℝ)..1, g₂ s ≤ (2 * initNorm ^ 2 / lam_star) / T := by
    have hβ_pos : 0 < T * lam_star := by positivity
    have hint_exp2 := integral_exp_neg_mul_le hβ_pos
    dsimp only [g₂]
    rw [intervalIntegral.integral_const_mul]
    calc
      2 * initNorm ^ 2 * ∫ s in (0 : ℝ)..1, Real.exp (-(T * lam_star) * s)
          ≤ 2 * initNorm ^ 2 * (1 / (T * lam_star)) :=
        mul_le_mul_of_nonneg_left hint_exp2 (by positivity)
      _ = (2 * initNorm ^ 2 / lam_star) / T := by
        ring
  have hint_c₃ :
      ∫ _ in (0 : ℝ)..1, c₃ ≤ (8 * D_star ^ 2 / lam_star ^ 2) / T := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    have hT_le_sq : T ≤ T ^ 2 := by nlinarith
    have hinv_le : 1 / T ^ 2 ≤ 1 / T := one_div_le_one_div_of_le hT_pos hT_le_sq
    have hc₃_eq : (1 - 0 : ℝ) * c₃ = (8 * D_star ^ 2 / lam_star ^ 2) * (1 / T ^ 2) := by
      dsimp only [c₃]
      field_simp [hT_pos.ne', hlam.ne']
      ring
    rw [hc₃_eq]
    calc
      (8 * D_star ^ 2 / lam_star ^ 2) * (1 / T ^ 2)
          ≤ (8 * D_star ^ 2 / lam_star ^ 2) * (1 / T) :=
        mul_le_mul_of_nonneg_left hinv_le (by positivity)
      _ = (8 * D_star ^ 2 / lam_star ^ 2) / T := by ring
  have hint_g : ∫ s in (0 : ℝ)..1, (g₁ s + (g₂ s + c₃)) ≤ C / T := by
    rw [intervalIntegral.integral_add hg₁_int (hg₂_int.add intervalIntegrable_const),
        intervalIntegral.integral_add hg₂_int intervalIntegrable_const]
    have hC_split :
        (2 * B * ((2 * initNorm + 2 * D_star) / lam_star)) / T +
          ((2 * initNorm ^ 2 / lam_star) / T + (8 * D_star ^ 2 / lam_star ^ 2) / T) = C / T := by
      dsimp only [C]
      ring
    linarith
  calc
    |(∫ s in (0 : ℝ)..1, (a T s) ^ 2) - action b|
        = |∫ s in (0 : ℝ)..1, ((a T s) ^ 2 - (b s) ^ 2)| := by
          unfold action
          rw [← intervalIntegral.integral_sub ha2_int hb2_int]
    _ ≤ ∫ s in (0 : ℝ)..1, |(a T s) ^ 2 - (b s) ^ 2| :=
          intervalIntegral.abs_integral_le_integral_abs (by norm_num)
    _ ≤ ∫ s in (0 : ℝ)..1, (g₁ s + (g₂ s + c₃)) :=
          intervalIntegral.integral_mono_on (by norm_num) (ha2_int.sub hb2_int).abs hg_int hpt_le
    _ ≤ C / T := hint_g

/-- Part 3: Exact uniform (`sup`) limit on `[δ, 1]` for every `δ ∈ (0, 1)` (without assuming
`initNorm = 0`), and on `[0, 1]` whenever `initNorm = 0`. -/
private lemma part3_uniform_sup_limit : Part3_UniformSupLimit := by
  intro b a lam_star D_star initNorm T_thresh hhyp
  rcases hhyp with ⟨hlam, _hD, hinit, hT_thresh, hb_cont, _hb_nn, ha_hyp⟩
  let T₀ : ℝ := T_thresh + 1
  have hT₀_pos : 0 < T₀ := by dsimp only [T₀]; linarith
  refine ⟨?_, ?_⟩
  · intro δ hδ
    have hδ_pos : 0 < δ := hδ.1
    have hδ_le : δ ≤ 1 := hδ.2.le
    have hsub : Set.Icc δ 1 ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc_left hδ_pos.le
    let C : ℝ := 2 * initNorm / (lam_star * δ) + 2 * D_star / lam_star
    refine tendsto_of_abs_sub_le_div hT₀_pos (C := C) fun T hT => ?_
    have hT_gt : T > T_thresh := by dsimp only [T₀] at hT; linarith
    have hT_pos : 0 < T := hT₀_pos.trans_le hT
    obtain ⟨ha_cont, ha_pt⟩ := ha_hyp T hT_gt
    refine abs_sSup_image_Icc_sub_le hδ_le (ha_cont.mono hsub) (hb_cont.mono hsub) fun s hs => ?_
    have hdiff := (ha_pt s (hsub hs)).2
    have hexp_mono : Real.exp (-T * lam_star * s / 2) ≤ Real.exp (-(T * lam_star * δ / 2)) := by
      apply Real.exp_le_exp.mpr
      have hrate : 0 ≤ T * lam_star / 2 := by positivity
      have hmul : T * lam_star / 2 * δ ≤ T * lam_star / 2 * s :=
        mul_le_mul_of_nonneg_left hs.1 hrate
      have h1 : -T * lam_star * s / 2 = -(T * lam_star / 2 * s) := by ring
      have h2 : -(T * lam_star * δ / 2) = -(T * lam_star / 2 * δ) := by ring
      rw [h1, h2]
      linarith
    have hx_pos : 0 < T * lam_star * δ / 2 := by positivity
    have hexp_le : Real.exp (-T * lam_star * s / 2) ≤ 1 / (T * lam_star * δ / 2) :=
      hexp_mono.trans (exp_neg_le_inv hx_pos)
    have hmul_le :
        Real.exp (-T * lam_star * s / 2) * initNorm ≤
          (1 / (T * lam_star * δ / 2)) * initNorm :=
      mul_le_mul_of_nonneg_right hexp_le hinit
    have heq :
        (1 / (T * lam_star * δ / 2)) * initNorm + 2 * D_star / (T * lam_star) = C / T := by
      dsimp only [C]
      field_simp [hT_pos.ne', hlam.ne', hδ_pos.ne']
      ring
    linarith
  · intro hinit0
    let C : ℝ := 2 * D_star / lam_star
    refine tendsto_of_abs_sub_le_div hT₀_pos (C := C) fun T hT => ?_
    have hT_gt : T > T_thresh := by dsimp only [T₀] at hT; linarith
    obtain ⟨ha_cont, ha_pt⟩ := ha_hyp T hT_gt
    refine abs_sSup_image_Icc_sub_le (by norm_num : (0 : ℝ) ≤ 1) ha_cont hb_cont fun s hs => ?_
    have hdiff := (ha_pt s hs).2
    rw [hinit0, mul_zero, zero_add] at hdiff
    have heq : 2 * D_star / (T * lam_star) = C / T := by
      dsimp only [C]
      ring
    rwa [heq] at hdiff

/-- Part 4: Cauchy–Schwarz and supremum optimality inequalities together with exact constant-speed
equality characterizations on `[0, 1]`. -/
private lemma part4_geodesic_optimality : Part4_GeodesicOptimality := by
  intro b hb_cont _hb_nn
  let L : ℝ := length b
  let M : ℝ := sSup (b '' Set.Icc (0 : ℝ) 1)
  have hb_int : IntervalIntegrable b MeasureTheory.volume 0 1 :=
    hb_cont.intervalIntegrable_of_Icc (by norm_num)
  have hb2_int : IntervalIntegrable (fun s : ℝ => (b s) ^ 2) MeasureTheory.volume 0 1 :=
    (hb_cont.pow 2).intervalIntegrable_of_Icc (by norm_num)
  have hvar : ∫ s in (0 : ℝ)..1, (b s - L) ^ 2 = action b - L ^ 2 := by
    have hpoint :
        (fun s : ℝ => (b s - L) ^ 2) = fun s => ((b s) ^ 2 - 2 * L * b s) + L ^ 2 := by
      ext s
      ring
    rw [hpoint]
    have h1 : IntervalIntegrable (fun s : ℝ => 2 * L * b s) MeasureTheory.volume 0 1 :=
      hb_int.const_mul (2 * L)
    have h2 : IntervalIntegrable (fun s : ℝ => (b s) ^ 2 - 2 * L * b s) MeasureTheory.volume 0 1 :=
      hb2_int.sub h1
    rw [intervalIntegral.integral_add h2 intervalIntegrable_const,
        intervalIntegral.integral_sub hb2_int h1,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, smul_eq_mul]
    change action b - 2 * L * L + (1 - 0) * L ^ 2 = action b - L ^ 2
    ring
  have hvar_nn : 0 ≤ ∫ s in (0 : ℝ)..1, (b s - L) ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => sq_nonneg _)
  have hcs : L ^ 2 ≤ action b := by linarith
  have hcs_iff : L ^ 2 = action b ↔ ∀ s ∈ Set.Icc (0 : ℝ) 1, b s = L := by
    constructor
    · intro heq
      have hint0 : ∫ s in (0 : ℝ)..1, (b s - L) ^ 2 = 0 := by linarith
      have hzero :=
        eq_zero_of_integral_eq_zero_of_continuousOn_nonneg
          ((hb_cont.sub continuousOn_const).pow 2)
          (fun _ _ => sq_nonneg _)
          hint0
      intro s hs
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hzero s hs))
    · intro hconst
      have hint0 : ∫ s in (0 : ℝ)..1, (b s - L) ^ 2 = 0 := by
        calc
          ∫ s in (0 : ℝ)..1, (b s - L) ^ 2 = ∫ _ in (0 : ℝ)..1, (0 : ℝ) := by
            apply intervalIntegral.integral_congr
            intro s hs
            rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
            dsimp only
            rw [hconst s hs, sub_self]
            norm_num
          _ = 0 := intervalIntegral.integral_zero
      linarith
  obtain ⟨_, _, xM, hxM_mem, hxM_eq, hM_ge⟩ :=
    exists_sSup_image_Icc (by norm_num : (0 : ℝ) ≤ 1) hb_cont
  have hsup_gap : ∫ s in (0 : ℝ)..1, (M - b s) = M - L := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const hb_int,
        intervalIntegral.integral_const, smul_eq_mul]
    change (1 - 0) * M - L = M - L
    ring
  have hgap_nn : 0 ≤ ∫ s in (0 : ℝ)..1, (M - b s) :=
    intervalIntegral.integral_nonneg (by norm_num) (fun s hs => sub_nonneg.mpr (hM_ge s hs))
  have hsup_le : L ≤ M := by linarith
  have hsup_iff : L = M ↔ ∀ s ∈ Set.Icc (0 : ℝ) 1, b s = L := by
    constructor
    · intro heq
      have hint0 : ∫ s in (0 : ℝ)..1, (M - b s) = 0 := by linarith
      have hzero :=
        eq_zero_of_integral_eq_zero_of_continuousOn_nonneg
          (continuousOn_const.sub hb_cont)
          (fun s hs => sub_nonneg.mpr (hM_ge s hs))
          hint0
      intro s hs
      have hMs : M - b s = 0 := hzero s hs
      linarith
    · intro hconst
      exact (hconst xM hxM_mem).symm.trans hxM_eq
  exact ⟨hcs, hcs_iff, hsup_le, hsup_iff⟩

/-- Main theorem combining Parts 1, 2, 3, and 4 of Theorem `thm:geodesic-optimality`. -/
theorem target_theorem : TargetProp :=
  ⟨part1_l1_limit,
   part2_l2_limit,
   part3_uniform_sup_limit,
   part4_geodesic_optimality⟩

/-- Non-vacuity witness simultaneously inhabiting both the generic non-zero initial transient
regime (`initNorm = 1 > 0`, with exact boundary-layer profile `a T s = b s + exp(-T s / 2)`) and
the zero-transient regime (`initNorm = 0`, with non-trivial `a₀ T s = b s + 1 / T ≠ b s`) over the
strictly positive non-constant speed `b s = 1 + s` on `[0, 1]`. -/
theorem hypotheses_satisfiable : WitnessProp := by
  let b : ℝ → ℝ := fun s => 1 + s
  let lam_star : ℝ := 1
  let D_star : ℝ := 1
  let initNorm : ℝ := 1
  let T_thresh : ℝ := 1
  let a : ℝ → ℝ → ℝ := fun T s => b s + Real.exp (-T * lam_star * s / 2) * initNorm
  let a₀ : ℝ → ℝ → ℝ := fun T s => b s + D_star / (T * lam_star)
  have hlam : 0 < lam_star := by dsimp only [lam_star]; norm_num
  have hD : 0 < D_star := by dsimp only [D_star]; norm_num
  have hinit : 0 < initNorm := by dsimp only [initNorm]; norm_num
  have hT_thresh : 0 < T_thresh := by dsimp only [T_thresh]; norm_num
  have hb_cont : ContinuousOn b (Set.Icc (0 : ℝ) 1) :=
    (continuous_const.add continuous_id).continuousOn
  have hb_pos : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < b s := by
    intro s hs
    dsimp only [b]
    linarith [hs.1]
  have hb_nn : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ b s :=
    fun s hs => (hb_pos s hs).le
  have hb_nonconst : ∃ s₁ ∈ Set.Icc (0 : ℝ) 1, ∃ s₂ ∈ Set.Icc (0 : ℝ) 1, b s₁ ≠ b s₂ :=
    ⟨0, ⟨le_rfl, by norm_num⟩, 1, ⟨by norm_num, le_rfl⟩, by dsimp only [b]; norm_num⟩
  have ha_hyp : AdiabaticApproxHyp b a lam_star D_star initNorm T_thresh := by
    refine ⟨hlam, hD.le, hinit.le, hT_thresh.le, hb_cont, hb_nn, ?_⟩
    intro T hT
    have hT_pos : 0 < T := hT_thresh.trans hT
    refine ⟨?_, ?_⟩
    · have hexp_cont : Continuous fun s : ℝ => Real.exp (-T * lam_star * s / 2) * initNorm :=
        (Real.continuous_exp.comp
          ((continuous_const.mul continuous_id).div_const 2)).mul continuous_const
      exact hb_cont.add hexp_cont.continuousOn
    · intro s hs
      have hterm_nn : 0 ≤ Real.exp (-T * lam_star * s / 2) * initNorm := by positivity
      have hrem_nn : 0 ≤ 2 * D_star / (T * lam_star) := by positivity
      refine ⟨add_nonneg (hb_nn s hs) hterm_nn, ?_⟩
      have hsub : a T s - b s = Real.exp (-T * lam_star * s / 2) * initNorm := by
        dsimp only [a]; ring
      rw [hsub, abs_of_nonneg hterm_nn]
      linarith
  have ha₀_hyp : AdiabaticApproxHyp b a₀ lam_star D_star 0 T_thresh := by
    refine ⟨hlam, hD.le, le_rfl, hT_thresh.le, hb_cont, hb_nn, ?_⟩
    intro T hT
    have hT_pos : 0 < T := hT_thresh.trans hT
    refine ⟨hb_cont.add continuousOn_const, ?_⟩
    intro s hs
    have hterm_nn : 0 ≤ D_star / (T * lam_star) := by positivity
    refine ⟨add_nonneg (hb_nn s hs) hterm_nn, ?_⟩
    have hsub : a₀ T s - b s = D_star / (T * lam_star) := by
      dsimp only [a₀]; ring
    rw [hsub, abs_of_nonneg hterm_nn, mul_zero, zero_add]
    have htwo : 2 * D_star / (T * lam_star) = 2 * (D_star / (T * lam_star)) := by ring
    linarith
  have ha₀_ne : ∀ T : ℝ, T > T_thresh → ∀ s ∈ Set.Icc (0 : ℝ) 1, a₀ T s ≠ b s := by
    intro T hT s _
    have hT_pos : 0 < T := hT_thresh.trans hT
    have hterm_pos : 0 < D_star / (T * lam_star) := by positivity
    dsimp only [a₀]
    intro h
    linarith
  exact ⟨b, a, a₀, lam_star, D_star, initNorm, T_thresh,
    hlam, hD, hinit, hT_thresh, ha_hyp, hb_pos, hb_nonconst,
    fun _ _ _ _ => rfl, ha₀_hyp, ha₀_ne⟩

end QIMP.GeodesicOptimality
