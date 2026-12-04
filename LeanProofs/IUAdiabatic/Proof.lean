import LeanProofs.IUAdiabatic.Spec
import Mathlib.MeasureTheory.Integral.FundThmCalculus

/-!
# Formal Proof: Proposition `prop:iu-drazin` & Theorem `thm:iu-unconditional`

Proves the locked specification in `cases/2026_iu_adiabatic/Spec.lean`:
- `QIMP.IUAdiabatic.target_theorem : QIMP.IUAdiabatic.TargetProp`
- `QIMP.IUAdiabatic.hypotheses_satisfiable : QIMP.IUAdiabatic.WitnessProp`
-/

namespace QIMP.IUAdiabatic

open intervalIntegral

private lemma continuous_iuEnvelope (B_N C_N lam : ℝ) :
    Continuous (iuEnvelope B_N C_N lam) := by
  unfold iuEnvelope
  exact continuous_const.min
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))

private lemma iuEnvelope_nonneg {B_N C_N lam t : ℝ} (hB : 0 ≤ B_N) (hC : 0 ≤ C_N) :
    0 ≤ iuEnvelope B_N C_N lam t :=
  le_min hB (mul_nonneg hC (Real.exp_pos _).le)

private lemma exp_neg_mul_tstar {B_N C_N lam : ℝ} (hB : 0 < B_N) (hC : 0 < C_N)
    (hlam : 0 < lam) :
    C_N * Real.exp (-lam * (Real.log (C_N / B_N) / lam)) = B_N := by
  have h1 : -lam * (Real.log (C_N / B_N) / lam) = -Real.log (C_N / B_N) := by
    field_simp [hlam.ne']
    ring
  rw [h1, Real.exp_neg, Real.exp_log (div_pos hC hB)]
  field_simp [hB.ne', hC.ne']

private lemma integral_exp_bound {C_N lam a b : ℝ} (hC : 0 < C_N) (hlam : 0 < lam) :
    (∫ t in a..b, C_N * Real.exp (-lam * t)) ≤ (C_N / lam) * Real.exp (-lam * a) := by
  let F : ℝ → ℝ := fun t => -(C_N / lam) * Real.exp (-lam * t)
  have hderiv : ∀ t ∈ Set.uIcc a b, HasDerivAt F (C_N * Real.exp (-lam * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => -lam * x) (-lam) t := by
      simpa using (hasDerivAt_id t).const_mul (-lam)
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-lam * x))
        (Real.exp (-lam * t) * (-lam)) t := h1.exp
    have h3 : HasDerivAt F (-(C_N / lam) * (Real.exp (-lam * t) * (-lam))) t :=
      h2.const_mul (-(C_N / lam))
    convert h3 using 1
    field_simp [hlam.ne']
    ring
  have hint : IntervalIntegrable (fun t => C_N * Real.exp (-lam * t))
      MeasureTheory.volume a b :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F]
  have hpos : 0 ≤ (C_N / lam) * Real.exp (-lam * b) :=
    mul_nonneg (div_pos hC hlam).le (Real.exp_pos _).le
  linarith

private lemma integral_mul_exp_bound {C_N lam a b : ℝ} (hC : 0 < C_N) (hlam : 0 < lam)
    (hb : 0 ≤ b) :
    (∫ t in a..b, t * (C_N * Real.exp (-lam * t))) ≤
      (C_N / lam ^ 2) * (lam * a + 1) * Real.exp (-lam * a) := by
  let G : ℝ → ℝ := fun t => -(C_N / lam ^ 2) * (lam * t + 1) * Real.exp (-lam * t)
  have hderiv : ∀ t ∈ Set.uIcc a b, HasDerivAt G (t * (C_N * Real.exp (-lam * t))) t := by
    intro t _
    have hlin : HasDerivAt (fun x : ℝ => lam * x + 1) lam t := by
      simpa using ((hasDerivAt_id t).const_mul lam).add_const 1
    have hlin2 : HasDerivAt (fun x : ℝ => -(C_N / lam ^ 2) * (lam * x + 1))
        (-(C_N / lam ^ 2) * lam) t :=
      hlin.const_mul (-(C_N / lam ^ 2))
    have hexp : HasDerivAt (fun x : ℝ => Real.exp (-lam * x))
        (Real.exp (-lam * t) * (-lam)) t := by
      have h1 : HasDerivAt (fun x : ℝ => -lam * x) (-lam) t := by
        simpa using (hasDerivAt_id t).const_mul (-lam)
      exact h1.exp
    have hprod := hlin2.mul hexp
    convert hprod using 1
    field_simp [hlam.ne']
    ring
  have hint : IntervalIntegrable (fun t => t * (C_N * Real.exp (-lam * t)))
      MeasureTheory.volume a b :=
    (continuous_id.mul
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [G]
  have hpos : 0 ≤ (C_N / lam ^ 2) * (lam * b + 1) * Real.exp (-lam * b) := by
    apply mul_nonneg
    · apply mul_nonneg
      · exact (div_pos hC (sq_pos_of_pos hlam)).le
      · linarith [mul_nonneg hlam.le hb]
    · exact (Real.exp_pos _).le
  linarith

private lemma integral_linear (B_N a : ℝ) :
    (∫ t in (0 : ℝ)..a, t * B_N) = (1 / 2) * B_N * a ^ 2 := by
  let F : ℝ → ℝ := fun t => (1 / 2) * B_N * t ^ 2
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) a, HasDerivAt F (t * B_N) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => x * x) (1 * t + t * 1) t :=
      (hasDerivAt_id t).mul (hasDerivAt_id t)
    have h2 : HasDerivAt F ((1 / 2) * B_N * (1 * t + t * 1)) t := by
      have hsq : F = fun x => (1 / 2) * B_N * (x * x) := by
        ext x; simp [F, sq]
      rw [hsq]
      exact h1.const_mul ((1 / 2) * B_N)
    convert h2 using 1
    ring
  have hint : IntervalIntegrable (fun t => t * B_N) MeasureTheory.volume 0 a :=
    (continuous_id.mul continuous_const).intervalIntegrable 0 a
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [F]

private lemma integral_iuEnvelope_le {B_N C_N lam M : ℝ}
    (hB : 0 < B_N) (hBC : B_N ≤ C_N) (hlam : 0 < lam) (hM : 0 ≤ M) :
    (∫ t in (0 : ℝ)..M, iuEnvelope B_N C_N lam t) ≤
      (B_N / lam) * (1 + Real.log (C_N / B_N)) := by
  have hC : 0 < C_N := lt_of_lt_of_le hB hBC
  have hlog : 0 ≤ Real.log (C_N / B_N) := Real.log_nonneg ((one_le_div hB).mpr hBC)
  set L := Real.log (C_N / B_N)
  set tstar := L / lam
  have htstar : 0 ≤ tstar := div_nonneg hlog hlam.le
  have hcont := continuous_iuEnvelope B_N C_N lam
  by_cases hcase : M ≤ tstar
  · have h1 : (∫ t in (0 : ℝ)..M, iuEnvelope B_N C_N lam t) ≤ ∫ _ in (0 : ℝ)..M, B_N := by
      apply intervalIntegral.integral_mono_on hM (hcont.intervalIntegrable 0 M)
        (continuous_const.intervalIntegrable 0 M)
      intro t _
      exact min_le_left _ _
    have h2 : (∫ _ in (0 : ℝ)..M, B_N) = M * B_N := by
      simp [intervalIntegral.integral_const]
    have h3 : M * B_N ≤ tstar * B_N := mul_le_mul_of_nonneg_right hcase hB.le
    have h4 : tstar * B_N = (B_N / lam) * L := by
      simp only [tstar]
      ring
    have h5 : (B_N / lam) * L ≤ (B_N / lam) * (1 + L) := by
      apply mul_le_mul_of_nonneg_left _ (div_pos hB hlam).le
      linarith
    linarith
  · push_neg at hcase
    have hsplit : (∫ t in (0 : ℝ)..M, iuEnvelope B_N C_N lam t) =
        (∫ t in (0 : ℝ)..tstar, iuEnvelope B_N C_N lam t) +
        (∫ t in tstar..M, iuEnvelope B_N C_N lam t) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable 0 tstar) (hcont.intervalIntegrable tstar M)).symm
    have hpart1 : (∫ t in (0 : ℝ)..tstar, iuEnvelope B_N C_N lam t) ≤ (B_N / lam) * L := by
      have h1 : (∫ t in (0 : ℝ)..tstar, iuEnvelope B_N C_N lam t) ≤
          ∫ _ in (0 : ℝ)..tstar, B_N := by
        apply intervalIntegral.integral_mono_on htstar (hcont.intervalIntegrable 0 tstar)
          (continuous_const.intervalIntegrable 0 tstar)
        intro t _
        exact min_le_left _ _
      have h2 : (∫ _ in (0 : ℝ)..tstar, B_N) = (B_N / lam) * L := by
        simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, tstar]
        ring
      linarith
    have hpart2 : (∫ t in tstar..M, iuEnvelope B_N C_N lam t) ≤ B_N / lam := by
      have h1 : (∫ t in tstar..M, iuEnvelope B_N C_N lam t) ≤
          ∫ t in tstar..M, C_N * Real.exp (-lam * t) := by
        apply intervalIntegral.integral_mono_on hcase.le (hcont.intervalIntegrable tstar M)
          ((continuous_const.mul
            (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable tstar M)
        intro t _
        exact min_le_right _ _
      have h2 := integral_exp_bound (a := tstar) (b := M) hC hlam
      have h3 : (C_N / lam) * Real.exp (-lam * tstar) = B_N / lam := by
        have hexp := exp_neg_mul_tstar hB hC hlam
        calc
          (C_N / lam) * Real.exp (-lam * tstar)
              = (C_N * Real.exp (-lam * tstar)) / lam := by ring
          _ = B_N / lam := by rw [hexp]
      linarith
    linarith

private lemma integral_mul_iuEnvelope_le {B_N C_N lam M : ℝ}
    (hB : 0 < B_N) (hBC : B_N ≤ C_N) (hlam : 0 < lam) (hM : 0 ≤ M) :
    (∫ t in (0 : ℝ)..M, t * iuEnvelope B_N C_N lam t) ≤
      (B_N / lam ^ 2) * (1 + Real.log (C_N / B_N) + (1 / 2) * (Real.log (C_N / B_N)) ^ 2) := by
  have hC : 0 < C_N := lt_of_lt_of_le hB hBC
  have hlog : 0 ≤ Real.log (C_N / B_N) := Real.log_nonneg ((one_le_div hB).mpr hBC)
  set L := Real.log (C_N / B_N)
  set tstar := L / lam
  have htstar : 0 ≤ tstar := div_nonneg hlog hlam.le
  have hcont : Continuous (fun t => t * iuEnvelope B_N C_N lam t) :=
    continuous_id.mul (continuous_iuEnvelope B_N C_N lam)
  by_cases hcase : M ≤ tstar
  · have h1 : (∫ t in (0 : ℝ)..M, t * iuEnvelope B_N C_N lam t) ≤
        ∫ t in (0 : ℝ)..M, t * B_N := by
      apply intervalIntegral.integral_mono_on hM (hcont.intervalIntegrable 0 M)
        ((continuous_id.mul continuous_const).intervalIntegrable 0 M)
      intro t ht
      exact mul_le_mul_of_nonneg_left (min_le_left _ _) ht.1
    rw [integral_linear] at h1
    have hsq : M ^ 2 ≤ tstar ^ 2 := sq_le_sq' (by linarith) hcase
    have h2 : (1 / 2) * B_N * M ^ 2 ≤ (1 / 2) * B_N * tstar ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    have h3 : (1 / 2) * B_N * tstar ^ 2 = (B_N / lam ^ 2) * ((1 / 2) * L ^ 2) := by
      simp only [tstar]
      ring
    have h4 : (B_N / lam ^ 2) * ((1 / 2) * L ^ 2) ≤
        (B_N / lam ^ 2) * (1 + L + (1 / 2) * L ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (div_pos hB (sq_pos_of_pos hlam)).le
      linarith
    linarith
  · push_neg at hcase
    have hsplit : (∫ t in (0 : ℝ)..M, t * iuEnvelope B_N C_N lam t) =
        (∫ t in (0 : ℝ)..tstar, t * iuEnvelope B_N C_N lam t) +
        (∫ t in tstar..M, t * iuEnvelope B_N C_N lam t) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable 0 tstar) (hcont.intervalIntegrable tstar M)).symm
    have hpart1 : (∫ t in (0 : ℝ)..tstar, t * iuEnvelope B_N C_N lam t) ≤
        (B_N / lam ^ 2) * ((1 / 2) * L ^ 2) := by
      have h1 : (∫ t in (0 : ℝ)..tstar, t * iuEnvelope B_N C_N lam t) ≤
          ∫ t in (0 : ℝ)..tstar, t * B_N := by
        apply intervalIntegral.integral_mono_on htstar (hcont.intervalIntegrable 0 tstar)
          ((continuous_id.mul continuous_const).intervalIntegrable 0 tstar)
        intro t ht
        exact mul_le_mul_of_nonneg_left (min_le_left _ _) ht.1
      rw [integral_linear] at h1
      have h2 : (1 / 2) * B_N * tstar ^ 2 = (B_N / lam ^ 2) * ((1 / 2) * L ^ 2) := by
        simp only [tstar]
        ring
      linarith
    have hpart2 : (∫ t in tstar..M, t * iuEnvelope B_N C_N lam t) ≤
        (B_N / lam ^ 2) * (1 + L) := by
      have h1 : (∫ t in tstar..M, t * iuEnvelope B_N C_N lam t) ≤
          ∫ t in tstar..M, t * (C_N * Real.exp (-lam * t)) := by
        apply intervalIntegral.integral_mono_on hcase.le (hcont.intervalIntegrable tstar M)
          ((continuous_id.mul
            (continuous_const.mul
              (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).intervalIntegrable tstar M)
        intro t ht
        have ht0 : 0 ≤ t := le_trans htstar ht.1
        exact mul_le_mul_of_nonneg_left (min_le_right _ _) ht0
      have h2 := integral_mul_exp_bound (a := tstar) (b := M) hC hlam hM
      have h3 : (C_N / lam ^ 2) * (lam * tstar + 1) * Real.exp (-lam * tstar) =
          (B_N / lam ^ 2) * (1 + L) := by
        have hexp := exp_neg_mul_tstar hB hC hlam
        have hlt : lam * tstar = L := by
          simp only [tstar]
          field_simp [hlam.ne']
        rw [hlt]
        calc
          (C_N / lam ^ 2) * (L + 1) * Real.exp (-lam * tstar)
              = ((C_N * Real.exp (-lam * tstar)) / lam ^ 2) * (1 + L) := by ring
          _ = (B_N / lam ^ 2) * (1 + L) := by rw [hexp]
      linarith
    linarith

theorem target_theorem : TargetProp := by
  constructor
  · -- PropIUDrazin
    intro B_N C_N lam M g hB hBC hlam hM hg_cont hg_bound
    have h1 : (∫ t in (0 : ℝ)..M, g t) ≤ ∫ t in (0 : ℝ)..M, iuEnvelope B_N C_N lam t := by
      apply intervalIntegral.integral_mono_on hM (hg_cont.intervalIntegrable 0 M)
        ((continuous_iuEnvelope B_N C_N lam).intervalIntegrable 0 M)
      intro t ht
      exact (hg_bound t ht.1).2
    exact le_trans h1 (integral_iuEnvelope_le hB hBC hlam hM)
  · -- ThmIUUnconditional
    intro B_N C_N lam L_N T s M err hB hBC hlam hLN hT hs hM _ herr
    have hTs : 0 ≤ T * s := mul_nonneg hT.le hs.1
    have h1 := integral_iuEnvelope_le hB hBC hlam hTs
    have h2 := integral_mul_iuEnvelope_le hB hBC hlam hM
    have h3 : (1 / T) * (∫ τ in (0 : ℝ)..(T * s), iuEnvelope B_N C_N lam τ) ≤
        (1 / T) * ((B_N / lam) * (1 + Real.log (C_N / B_N))) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h4 : (s * L_N / T) * (∫ τ in (0 : ℝ)..M, τ * iuEnvelope B_N C_N lam τ) ≤
        (s * L_N / T) *
          ((B_N / lam ^ 2) * (1 + Real.log (C_N / B_N) + (1 / 2) * (Real.log (C_N / B_N)) ^ 2)) :=
      mul_le_mul_of_nonneg_left h2 (div_nonneg (mul_nonneg hs.1 hLN) hT.le)
    have h5 : (1 / T) * ((B_N / lam) * (1 + Real.log (C_N / B_N))) =
        (B_N / (lam * T)) * (1 + Real.log (C_N / B_N)) := by ring
    have h6 : (s * L_N / T) *
          ((B_N / lam ^ 2) * (1 + Real.log (C_N / B_N) + (1 / 2) * (Real.log (C_N / B_N)) ^ 2)) =
        (s * L_N * B_N / (lam ^ 2 * T)) *
          (1 + Real.log (C_N / B_N) + (1 / 2) * (Real.log (C_N / B_N)) ^ 2) := by ring
    linarith

theorem hypotheses_satisfiable : WitnessProp := by
  refine ⟨1, Real.exp 1, 1, 1, 1, 1, 2, 1, iuEnvelope 1 (Real.exp 1) 1, ?_⟩
  have hexp1 : (1 : ℝ) < Real.exp 1 := by
    simp [Real.one_lt_exp_iff]
  have hlog : Real.log (Real.exp 1 / 1) / 1 = 1 := by
    simp [Real.log_exp]
  refine ⟨by norm_num, hexp1, by norm_num, by norm_num, by norm_num, rfl,
    ⟨by norm_num, by norm_num⟩, by norm_num, ?_, by norm_num,
    continuous_iuEnvelope 1 (Real.exp 1) 1, ?_, ?_⟩
  · rw [hlog]; norm_num
  · intro t _
    exact ⟨iuEnvelope_nonneg (by norm_num) (Real.exp_pos 1).le, le_rfl⟩
  · have hpart1 : (1 : ℝ) ≤ ∫ τ in (0 : ℝ)..(1 * 1), iuEnvelope 1 (Real.exp 1) 1 τ := by
      have h1 : (∫ _ in (0 : ℝ)..(1 : ℝ), (1 : ℝ)) ≤
          ∫ τ in (0 : ℝ)..(1 : ℝ), iuEnvelope 1 (Real.exp 1) 1 τ := by
        apply intervalIntegral.integral_mono_on (by norm_num)
          (continuous_const.intervalIntegrable 0 1)
          ((continuous_iuEnvelope 1 (Real.exp 1) 1).intervalIntegrable 0 1)
        intro τ hτ
        unfold iuEnvelope
        apply le_min le_rfl
        have harg : (0 : ℝ) ≤ 1 + -1 * τ := by linarith [hτ.2]
        calc
          (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
          _ ≤ Real.exp (1 + -1 * τ) := Real.exp_le_exp.mpr harg
          _ = Real.exp 1 * Real.exp (-1 * τ) := Real.exp_add 1 (-1 * τ)
      simpa [intervalIntegral.integral_const] using h1
    have hpart2 : (0 : ℝ) ≤ ∫ τ in (0 : ℝ)..2, τ * iuEnvelope 1 (Real.exp 1) 1 τ := by
      apply intervalIntegral.integral_nonneg (by norm_num)
      intro τ hτ
      exact mul_nonneg hτ.1 (iuEnvelope_nonneg (by norm_num) (Real.exp_pos 1).le)
    have hsimp1 : (1 / 1 : ℝ) * (∫ τ in (0 : ℝ)..(1 * 1), iuEnvelope 1 (Real.exp 1) 1 τ) =
        ∫ τ in (0 : ℝ)..(1 * 1), iuEnvelope 1 (Real.exp 1) 1 τ := by ring
    have hsimp2 : (1 * 1 / 1 : ℝ) * (∫ τ in (0 : ℝ)..2, τ * iuEnvelope 1 (Real.exp 1) 1 τ) =
        ∫ τ in (0 : ℝ)..2, τ * iuEnvelope 1 (Real.exp 1) 1 τ := by ring
    rw [hsimp1, hsimp2]
    linarith

end QIMP.IUAdiabatic
