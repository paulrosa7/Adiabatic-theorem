import LeanProofs.IUSecondOrder.Spec
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Formal Proof: Proposition `prop:liu-second-order`, Theorem `thm:iu-second-order`,
and Scenario 1 Detailed-Balance Bridge (`eq:dbDrivenRelaxation`)

Modular proof of the locked specification `cases/2026_06_iu_second_order/Spec.lean`:
1. `coreRemainderLemma` — exact affine change of variables `r ↦ T * (s - r)` and
   set-integral monotonicity over `Set.Ioc 0 (T * s) ⊆ Set.Ici 0`.
2. `propLIUSecondOrder` — local `O(1/T^2)` remainder and total tracking error bounds under LIU.
3. `thmIUSecondOrder` — global `O(1/T^2)` remainder and total tracking error bounds under IU.
4. `dbDrivenRelaxationBridge` — exact nonnegativity, `IntegrableOn (Set.Ici 0)`, improper
   integral `2 * D_* / λ_*`, and `2 * D_* / (T ^ 2 * λ_*)` remainder bound for
   `dbEnvelope D_* λ_* t = D_* * Real.exp (-λ_* * t / 2)`.
5. `target_theorem` — combined proof of `TargetProp`.
6. `hypotheses_satisfiable` — concrete strictly positive witness proving `WitnessProp`.
-/

namespace QIMP.IUSecondOrder

open MeasureTheory intervalIntegral

/-- Part 1: Core `O(1/T^2)` affine change-of-variables remainder bound for any
nonnegative Lebesgue-integrable envelope `k ∈ L^1([0, ∞))`. -/
theorem coreRemainderLemma : CoreRemainderLemma := by
  intro T s k hT hs hk_int hk_nonneg
  have hsub : (∫ r in (0 : ℝ)..s, k (T * (s - r))) = ∫ u in (0 : ℝ)..s, k (T * u) := by
    have h1 :=
      intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := s) (fun u => k (T * u)) s
    simpa only [sub_self, sub_zero] using h1
  have hmul : (∫ u in (0 : ℝ)..s, k (T * u)) = T⁻¹ * ∫ t in (0 : ℝ)..(T * s), k t := by
    have h2 := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := s) k hT.ne'
    simpa only [mul_zero, smul_eq_mul] using h2
  have hTs : 0 ≤ T * s := mul_nonneg hT.le hs.1
  have hsubset : Set.Ioc (0 : ℝ) (T * s) ⊆ Set.Ici (0 : ℝ) := fun _ ht => le_of_lt ht.1
  have hle : (∫ t in (0 : ℝ)..(T * s), k t) ≤ ∫ t in Set.Ici (0 : ℝ), k t := by
    rw [intervalIntegral.integral_of_le hTs]
    exact MeasureTheory.setIntegral_mono_set hk_int
      ((MeasureTheory.ae_restrict_iff' measurableSet_Ici).mpr
        (Filter.Eventually.of_forall fun t ht => hk_nonneg t ht))
      hsubset.eventuallyLE
  have hcoeff_nonneg : 0 ≤ (1 / T) * T⁻¹ := by positivity
  calc
    (1 / T) * (∫ r in (0 : ℝ)..s, k (T * (s - r)))
        = (1 / T) * (T⁻¹ * ∫ t in (0 : ℝ)..(T * s), k t) := by rw [hsub, hmul]
    _ = ((1 / T) * T⁻¹) * (∫ t in (0 : ℝ)..(T * s), k t) := by ring
    _ ≤ ((1 / T) * T⁻¹) * (∫ t in Set.Ici (0 : ℝ), k t) :=
        mul_le_mul_of_nonneg_left hle hcoeff_nonneg
    _ = (∫ t in Set.Ici (0 : ℝ), k t) / T ^ 2 := by
        simp only [div_eq_mul_inv, pow_two, mul_inv_rev]
        ring

/-- Part 2: Proposition `prop:liu-second-order` — Local `O(1/T^2)` adiabatic expansion
under LIU and an `L^1([0, ∞))` driven-relaxation envelope. -/
theorem propLIUSecondOrder : PropLIUSecondOrder := by
  intro C_A lam T s opNorm remErr firstOrderErr totalErr k
    _hCA _hlam hT hs hop _hrem _hfirst _htot hk_int hk_nonneg hrem_le hfirst_le htot_le
  have hcore : (1 / T) * (∫ r in (0 : ℝ)..s, k (T * (s - r))) ≤ L1norm k / T ^ 2 :=
    coreRemainderLemma T s k hT hs hk_int hk_nonneg
  have hrem_bound : remErr ≤ (L1norm k / T ^ 2) * opNorm := by
    calc
      remErr ≤ (opNorm / T) * (∫ r in (0 : ℝ)..s, k (T * (s - r))) := hrem_le
      _ = ((1 / T) * (∫ r in (0 : ℝ)..s, k (T * (s - r)))) * opNorm := by ring
      _ ≤ (L1norm k / T ^ 2) * opNorm := mul_le_mul_of_nonneg_right hcore hop
  refine ⟨hrem_bound, ?_⟩
  calc
    totalErr ≤ firstOrderErr + remErr := htot_le
    _ ≤ (C_A / (lam * T)) * opNorm + (L1norm k / T ^ 2) * opNorm :=
        add_le_add hfirst_le hrem_bound
    _ = (C_A / (lam * T) + L1norm k / T ^ 2) * opNorm := by ring

/-- Part 3a: Theorem `thm:iu-second-order` — Global `O(1/T^2)` adiabatic expansion
under Global IU and an `L^1([0, ∞))` driven-relaxation envelope. -/
theorem thmIUSecondOrder : ThmIUSecondOrder := by
  intro B_N C_N lam T s remGlobal firstOrderGlobal totalGlobal k
    _hBN _hBC _hlam hT hs _hrem _hfirst _htot hk_int hk_nonneg hrem_le hfirst_le htot_le
  have hcore : (1 / T) * (∫ r in (0 : ℝ)..s, k (T * (s - r))) ≤ L1norm k / T ^ 2 :=
    coreRemainderLemma T s k hT hs hk_int hk_nonneg
  have hrem_bound : remGlobal ≤ L1norm k / T ^ 2 := hrem_le.trans hcore
  exact ⟨hrem_bound, htot_le.trans (add_le_add hfirst_le hrem_bound)⟩

/-- Part 3b: Scenario 1 detailed-balance bridge (`eq:dbDrivenRelaxation`):
proves nonnegativity, `IntegrableOn` over `[0, ∞)`, exact improper integral `2 * D_* / λ_*`,
and recovery of the exact `2 * D_* / (T ^ 2 * λ_*)` remainder bound. -/
theorem dbDrivenRelaxationBridge : DBDrivenRelaxationBridge := by
  intro D_star lam_star hD hlam
  have h_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ dbEnvelope D_star lam_star t := fun _ _ =>
    mul_nonneg hD (Real.exp_pos _).le
  let F : ℝ → ℝ := fun t => -(2 * D_star / lam_star) * Real.exp (-lam_star * t / 2)
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt F (dbEnvelope D_star lam_star x) x := by
    intro x _
    have hlin : HasDerivAt (fun t : ℝ => -lam_star * t / 2) ((-lam_star * 1) / 2) x :=
      ((hasDerivAt_id' x).const_mul (-lam_star)).div_const 2
    have hF :
        HasDerivAt F
          (-(2 * D_star / lam_star) * (Real.exp (-lam_star * x / 2) * ((-lam_star * 1) / 2))) x :=
      hlin.exp.const_mul (-(2 * D_star / lam_star))
    have hval :
        -(2 * D_star / lam_star) * (Real.exp (-lam_star * x / 2) * ((-lam_star * 1) / 2)) =
          dbEnvelope D_star lam_star x := by
      unfold dbEnvelope
      calc
        -(2 * D_star / lam_star) * (Real.exp (-lam_star * x / 2) * ((-lam_star * 1) / 2))
            = (lam_star / lam_star) * (D_star * Real.exp (-lam_star * x / 2)) := by ring
        _ = D_star * Real.exp (-lam_star * x / 2) := by rw [div_self hlam.ne', one_mul]
    exact hval ▸ hF
  have hg_pos : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ dbEnvelope D_star lam_star x := fun x hx =>
    h_nonneg x (le_of_lt hx)
  have hF_lim : Filter.Tendsto F Filter.atTop (nhds (0 : ℝ)) := by
    have hneg : -lam_star / 2 < 0 := by linarith
    have hlin_lim : Filter.Tendsto (fun t : ℝ => -lam_star * t / 2) Filter.atTop Filter.atBot :=
      ((Filter.tendsto_const_mul_atBot_of_neg hneg).mpr Filter.tendsto_id).congr
        (fun t => by
          change (-lam_star / 2) * t = -lam_star * t / 2
          ring)
    have hexp_lim :
        Filter.Tendsto (fun t : ℝ => Real.exp (-lam_star * t / 2)) Filter.atTop (nhds (0 : ℝ)) :=
      Real.tendsto_exp_atBot.comp hlin_lim
    simpa only [F, mul_zero] using hexp_lim.const_mul (-(2 * D_star / lam_star))
  have h_int_Ioi : MeasureTheory.IntegrableOn (dbEnvelope D_star lam_star) (Set.Ioi (0 : ℝ)) :=
    MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' hderiv hg_pos hF_lim
  have h_int : MeasureTheory.IntegrableOn (dbEnvelope D_star lam_star) (Set.Ici (0 : ℝ)) :=
    integrableOn_Ici_iff_integrableOn_Ioi.mpr h_int_Ioi
  have h_eq :
      (∫ t in Set.Ici (0 : ℝ), D_star * Real.exp (-lam_star * t / 2)) = 2 * D_star / lam_star := by
    have hIoi :
        (∫ t in Set.Ioi (0 : ℝ), dbEnvelope D_star lam_star t) = 0 - F 0 :=
      MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hg_pos hF_lim
    calc
      (∫ t in Set.Ici (0 : ℝ), D_star * Real.exp (-lam_star * t / 2))
          = ∫ t in Set.Ici (0 : ℝ), dbEnvelope D_star lam_star t := rfl
      _ = ∫ t in Set.Ioi (0 : ℝ), dbEnvelope D_star lam_star t :=
          MeasureTheory.integral_Ici_eq_integral_Ioi
      _ = 0 - F 0 := hIoi
      _ = 2 * D_star / lam_star := by
          dsimp only [F]
          simp only [mul_zero, zero_div, Real.exp_zero, mul_one, zero_sub, neg_neg]
  refine ⟨h_nonneg, h_int, h_eq, ?_⟩
  intro T s hT hs
  have hcore := coreRemainderLemma T s (dbEnvelope D_star lam_star) hT hs h_int h_nonneg
  calc
    (1 / T) * (∫ r in (0 : ℝ)..s, dbEnvelope D_star lam_star (T * (s - r)))
        ≤ (∫ t in Set.Ici (0 : ℝ), dbEnvelope D_star lam_star t) / T ^ 2 := hcore
    _ = (2 * D_star / lam_star) / T ^ 2 := by
        simp only [dbEnvelope]
        rw [h_eq]
    _ = 2 * D_star / (T ^ 2 * lam_star) := by
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring

/-- Combined proof of the locked specification `TargetProp`. -/
theorem target_theorem : TargetProp :=
  ⟨coreRemainderLemma, propLIUSecondOrder, thmIUSecondOrder, dbDrivenRelaxationBridge⟩

/-- Mandatory non-vacuity witness proving `WitnessProp` with strictly positive
LIU and Global IU error bounds and `k(t) = exp (-t)` (`L1norm k = 1 > 0`). -/
theorem hypotheses_satisfiable : WitnessProp := by
  let I : ℝ := ∫ r in (0 : ℝ)..1, dbEnvelope 1 2 (2 * (1 - r))
  have hbridge := dbDrivenRelaxationBridge 1 2 (by norm_num) (by norm_num)
  have hL1 : L1norm (dbEnvelope 1 2) = 1 := by
    change (∫ t in Set.Ici (0 : ℝ), (1 : ℝ) * Real.exp (-(2 : ℝ) * t / 2)) = 1
    rw [hbridge.2.2.1]
    norm_num
  have hI_pos : 0 < I := by
    have hcont : Continuous (fun r : ℝ => dbEnvelope 1 2 (2 * (1 - r))) := by
      unfold dbEnvelope
      exact continuous_const.mul
        (((continuous_const.mul (continuous_const.mul (continuous_const.sub continuous_id))).div₀
          continuous_const (fun _ => by norm_num)).rexp)
    exact intervalIntegral.intervalIntegral_pos_of_pos
      (hcont.intervalIntegrable (0 : ℝ) 1)
      (fun r => by
        unfold dbEnvelope
        simpa only [one_mul] using Real.exp_pos (-2 * (2 * (1 - r)) / 2))
      zero_lt_one
  refine
    ⟨1, 2, 1, 1, Real.exp 1, 1, 2, 1, 1,
      (1 / 2) * I, 1 / 2, 1 / 2 + (1 / 2) * I,
      (1 / 2) * I, 1, 1 + (1 / 2) * I,
      dbEnvelope 1 2,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      by norm_num, by norm_num, by norm_num, by norm_num,
      by linarith [Real.add_one_le_exp (1 : ℝ)],
      by norm_num, by norm_num, ⟨by norm_num, le_rfl⟩, by norm_num,
      hbridge.2.1, hbridge.1, hL1, by rw [hL1]; norm_num,
      mul_pos (by norm_num) hI_pos, by norm_num,
      add_pos (by norm_num) (mul_pos (by norm_num) hI_pos),
      le_rfl, by norm_num, le_rfl,
      mul_pos (by norm_num) hI_pos, by norm_num,
      add_pos (by norm_num) (mul_pos (by norm_num) hI_pos),
      le_rfl, ?_, le_rfl⟩
  rw [div_one, Real.log_exp]
  norm_num

end QIMP.IUSecondOrder
