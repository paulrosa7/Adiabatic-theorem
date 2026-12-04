import LeanProofs.UniformityLPPL.Spec
import Mathlib.MeasureTheory.Integral.FundThmCalculus

/-!
# Proof Module: Sections `sec:uniformity-comparison` & `sec:liu-lppl`

Proves `QIMP.UniformityLPPL.target_theorem : TargetProp` and
`QIMP.UniformityLPPL.hypotheses_satisfiable : WitnessProp` against the locked
specification in `Spec.lean` (zero `sorry`, zero custom axioms).
-/

namespace QIMP.UniformityLPPL

open intervalIntegral

/-! ## Part A: Local Uniformity + Linearization Error `⇒` LIU with Rate `λ / 2` -/

private lemma partA_boundarySign : PartA_BoundarySign := by
  rintro s ⟨hs0, hs1⟩
  by_cases h : s ≤ 1 / 2
  · refine ⟨1, Or.inl rfl, ?_⟩
    rintro δ ⟨hδ0, hδ1⟩
    exact ⟨by linarith, by linarith⟩
  · refine ⟨-1, Or.inr rfl, ?_⟩
    rintro δ ⟨hδ0, hδ1⟩
    exact ⟨by linarith, by linarith⟩

private lemma partA_taylorRemainderIntegral : PartA_TaylorRemainderIntegral := by
  intro δ _
  let F : ℝ → ℝ := fun u => δ * u - (u * u) / 2
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) δ, HasDerivAt F (δ - u) u := by
    intro u _
    have h1 : HasDerivAt (fun x : ℝ => δ * x) (δ * 1) u := (hasDerivAt_id' u).const_mul δ
    have h2 : HasDerivAt (fun x : ℝ => (x * x) / 2) ((1 * u + u * 1) / 2) u :=
      ((hasDerivAt_id' u).mul (hasDerivAt_id' u)).div_const 2
    rw [show δ - u = δ * 1 - (1 * u + u * 1) / 2 by ring]
    exact h1.sub h2
  have hcont : Continuous (fun u : ℝ => δ - u) :=
    Continuous.sub continuous_const continuous_id
  have hint : IntervalIntegrable (fun u : ℝ => δ - u) MeasureTheory.volume 0 δ :=
    hcont.intervalIntegrable 0 δ
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  ring

private lemma partA_localUniformityToLIU : PartA_LocalUniformityToLIU := by
  intro C_A M_A lam eps opNorm t val _ _ hlam heps _ ht hbound
  set d : ℝ := min eps (1 / 2)
  have hd_pos : 0 < d := lt_min heps (by norm_num)
  let δ : ℝ := d * Real.exp (-lam * t / 2)
  have hexp_le : Real.exp (-lam * t / 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have hlt : 0 ≤ lam * t := mul_nonneg hlam.le ht
    linarith
  have hδ_mem : δ ∈ Set.Ioc (0 : ℝ) d := by
    refine ⟨mul_pos hd_pos (Real.exp_pos _), ?_⟩
    calc
      δ = d * Real.exp (-lam * t / 2) := rfl
      _ ≤ d * 1 := mul_le_mul_of_nonneg_left hexp_le hd_pos.le
      _ = d := mul_one d
  have h1 := hbound δ hδ_mem
  have hexp_eq : Real.exp (-lam * t / 2) = Real.exp (-(lam / 2) * t) := by
    congr 1
    ring
  have hexp_split :
      Real.exp (-lam * t) = Real.exp (-(lam / 2) * t) * Real.exp (-(lam / 2) * t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hEq :
      opNorm * (C_A * Real.exp (-lam * t) / δ + (M_A / 2) * δ) =
      (C_A / d + M_A * d / 2) * opNorm * Real.exp (-(lam / 2) * t) := by
    have hd_ne : d ≠ 0 := hd_pos.ne'
    have he_ne : Real.exp (-(lam / 2) * t) ≠ 0 := (Real.exp_pos _).ne'
    dsimp only [δ]
    rw [hexp_eq, hexp_split]
    field_simp [hd_ne, he_ne]
    ring
  exact h1.trans_eq hEq

/-! ## Part B: LIU + Exponential Lieb–Robinson `⇒` LPPL with `ξ = 1 / μ + v / λ` -/

private lemma integral_exp_lr (mu v d t_star : ℝ) (hmu : 0 < mu) (hv : 0 < v) :
    (∫ t in (0 : ℝ)..t_star, Real.exp (-mu * (d - v * t))) =
      (1 / (mu * v)) * (Real.exp (-mu * (d - v * t_star)) - Real.exp (-mu * d)) := by
  let F : ℝ → ℝ := fun t => (1 / (mu * v)) * Real.exp (-mu * (d - v * t))
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) t_star, HasDerivAt F (Real.exp (-mu * (d - v * t))) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => v * x) (v * 1) t := (hasDerivAt_id' t).const_mul v
    have h2 : HasDerivAt (fun x : ℝ => d - v * x) (-(v * 1)) t := h1.const_sub d
    have h3 : HasDerivAt (fun x : ℝ => -mu * (d - v * x)) (-mu * -(v * 1)) t :=
      h2.const_mul (-mu)
    have h4 : HasDerivAt (fun x : ℝ => Real.exp (-mu * (d - v * x)))
        (Real.exp (-mu * (d - v * t)) * (-mu * -(v * 1))) t := h3.exp
    have h5 : HasDerivAt F
        ((1 / (mu * v)) * (Real.exp (-mu * (d - v * t)) * (-mu * -(v * 1)))) t :=
      h4.const_mul (1 / (mu * v))
    have hval :
        Real.exp (-mu * (d - v * t)) =
          (1 / (mu * v)) * (Real.exp (-mu * (d - v * t)) * (-mu * -(v * 1))) := by
      field_simp [hmu.ne', hv.ne']
    rw [hval]
    exact h5
  have hcont : Continuous (fun t : ℝ => Real.exp (-mu * (d - v * t))) :=
    Continuous.rexp
      (Continuous.mul continuous_const
        (Continuous.sub continuous_const (Continuous.mul continuous_const continuous_id)))
  have hint :
      IntervalIntegrable (fun t : ℝ => Real.exp (-mu * (d - v * t))) MeasureTheory.volume 0 t_star :=
    hcont.intervalIntegrable 0 t_star
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  simp only [mul_zero, sub_zero]
  ring

private lemma partB_liebRobinsonIntegralBound : PartB_LiebRobinsonIntegralBound := by
  intro K_AB mu v d opNorm t_star hK hmu hv _ hop _
  rw [integral_exp_lr mu v d t_star hmu hv]
  have h1 :
      (1 / (mu * v)) * (Real.exp (-mu * (d - v * t_star)) - Real.exp (-mu * d)) ≤
      (1 / (mu * v)) * Real.exp (-mu * (d - v * t_star)) := by
    have hcoeff : 0 ≤ 1 / (mu * v) := div_nonneg zero_le_one (mul_pos hmu hv).le
    have hsub :
        Real.exp (-mu * (d - v * t_star)) - Real.exp (-mu * d) ≤
        Real.exp (-mu * (d - v * t_star)) := by
      linarith [Real.exp_pos (-mu * d)]
    exact mul_le_mul_of_nonneg_left hsub hcoeff
  have h2 :
      K_AB * opNorm * ((1 / (mu * v)) * (Real.exp (-mu * (d - v * t_star)) - Real.exp (-mu * d))) ≤
      K_AB * opNorm * ((1 / (mu * v)) * Real.exp (-mu * (d - v * t_star))) :=
    mul_le_mul_of_nonneg_left h1 (mul_nonneg hK hop)
  calc
    K_AB * opNorm * ((1 / (mu * v)) * (Real.exp (-mu * (d - v * t_star)) - Real.exp (-mu * d)))
      ≤ K_AB * opNorm * ((1 / (mu * v)) * Real.exp (-mu * (d - v * t_star))) := h2
    _ = (K_AB / (mu * v)) * opNorm * Real.exp (-mu * (d - v * t_star)) := by
      simp only [div_eq_mul_inv]
      ring

private lemma optimalTime_nonneg (mu v lam d : ℝ)
    (hmu : 0 < mu) (hv : 0 < v) (hlam : 0 < lam) (hd : 0 ≤ d) :
    0 ≤ optimalTime mu v lam d := by
  unfold optimalTime
  have hden : 0 < lam + mu * v := add_pos hlam (mul_pos hmu hv)
  exact div_nonneg (mul_nonneg hmu.le hd) hden.le

private lemma optimalTime_identities (mu v lam d : ℝ)
    (hmu : 0 < mu) (hv : 0 < v) (hlam : 0 < lam) :
    mu * (d - v * optimalTime mu v lam d) = lam * optimalTime mu v lam d ∧
    lam * optimalTime mu v lam d = d / xi mu v lam := by
  unfold optimalTime xi
  have hden : lam + mu * v ≠ 0 := (add_pos hlam (mul_pos hmu hv)).ne'
  have hxi : 1 / mu + v / lam ≠ 0 := (add_pos (div_pos zero_lt_one hmu) (div_pos hv hlam)).ne'
  constructor
  · field_simp [hden]
    ring
  · rw [eq_div_iff hxi]
    field_simp [hmu.ne', hlam.ne', hden]
    ring

private lemma partB_optimalTimeBalancing : PartB_OptimalTimeBalancing := by
  intro mu v lam d hmu hv hlam hd
  have hden : 0 < lam + mu * v := add_pos hlam (mul_pos hmu hv)
  have ht_pos : 0 < optimalTime mu v lam d := div_pos (mul_pos hmu hd) hden
  have hid := optimalTime_identities mu v lam d hmu hv hlam
  exact ⟨ht_pos, hid.1, hid.2⟩

private lemma partB_pointwiseLPPL : PartB_PointwiseLPPL := by
  intro C_A K_AB mu v lam d opNorm derivNorm _ hK hmu hv hlam hd hop hbound
  let t_star : ℝ := optimalTime mu v lam d
  have ht_nonneg : 0 ≤ t_star := optimalTime_nonneg mu v lam d hmu hv hlam hd
  have hbound_t := hbound t_star ht_nonneg
  have hLR :=
    partB_liebRobinsonIntegralBound K_AB mu v d opNorm t_star hK hmu hv hd hop ht_nonneg
  have hid :
      mu * (d - v * t_star) = lam * t_star ∧ lam * t_star = d / xi mu v lam :=
    optimalTime_identities mu v lam d hmu hv hlam
  have hexp1 : -mu * (d - v * t_star) = -d / xi mu v lam := by
    calc
      -mu * (d - v * t_star) = -(mu * (d - v * t_star)) := by ring
      _ = -(lam * t_star) := by rw [hid.1]
      _ = -(d / xi mu v lam) := by rw [hid.2]
      _ = -d / xi mu v lam := by ring
  have hexp2 : -lam * t_star = -d / xi mu v lam := by
    calc
      -lam * t_star = -(lam * t_star) := by ring
      _ = -(d / xi mu v lam) := by rw [hid.2]
      _ = -d / xi mu v lam := by ring
  calc
    derivNorm
      ≤ K_AB * opNorm * (∫ t in (0 : ℝ)..t_star, Real.exp (-mu * (d - v * t))) +
          C_A * opNorm * Real.exp (-lam * t_star) := hbound_t
    _ ≤ (K_AB / (mu * v)) * opNorm * Real.exp (-mu * (d - v * t_star)) +
          C_A * opNorm * Real.exp (-lam * t_star) := add_le_add_right hLR _
    _ = (K_AB / (mu * v)) * opNorm * Real.exp (-d / xi mu v lam) +
          C_A * opNorm * Real.exp (-d / xi mu v lam) := by rw [hexp1, hexp2]
    _ = (C_A + K_AB / (mu * v)) * opNorm * Real.exp (-d / xi mu v lam) := by ring

private lemma partB_integratedLPPL : PartB_IntegratedLPPL := by
  intro C_A K_AB mu v lam d derivNormFn _ _ _ _ _ _ hcont hbound
  let M : ℝ := (C_A + K_AB / (mu * v)) * Real.exp (-d / xi mu v lam)
  have hf : IntervalIntegrable derivNormFn MeasureTheory.volume 0 1 :=
    hcont.intervalIntegrable_of_Icc zero_le_one
  have hg_cont : Continuous (fun _ : ℝ => M) := continuous_const
  have hg : IntervalIntegrable (fun _ : ℝ => M) MeasureTheory.volume 0 1 :=
    hg_cont.intervalIntegrable 0 1
  calc
    (∫ s in (0 : ℝ)..1, derivNormFn s)
      ≤ ∫ _ in (0 : ℝ)..1, M := intervalIntegral.integral_mono_on zero_le_one hf hg hbound
    _ = M := by simp [intervalIntegral.integral_const]

/-! ## Exported Target Theorem and Non-Vacuity Witness -/

/-- Combined proof of Sections `sec:uniformity-comparison` (Part A) and
`sec:liu-lppl` (Part B). -/
theorem target_theorem : TargetProp :=
  ⟨partA_boundarySign,
   partA_taylorRemainderIntegral,
   partA_localUniformityToLIU,
   partB_liebRobinsonIntegralBound,
   partB_optimalTimeBalancing,
   partB_pointwiseLPPL,
   partB_integratedLPPL⟩

/-- Concrete non-vacuity witness showing all hypotheses of Parts A and B are
simultaneously strictly satisfiable at `C_A = 1, M_A = 2, K_AB = 1, mu = 1,
v = 1, lam = 1, eps = 1, d = 2, opNorm = 1, s = 1, t = 2, val = exp (-1),
derivNorm = exp (-1), derivNormFn = fun _ => exp (-1)`. -/
theorem hypotheses_satisfiable : WitnessProp := by
  refine ⟨1, 2, 1, 1, 1, 1, 1, 2, 1, 1, 2, Real.exp (-1), Real.exp (-1),
    (fun _ : ℝ => Real.exp (-1)), ?_⟩
  have hPartA :
      ∀ δ : ℝ, δ ∈ Set.Ioc (0 : ℝ) (min (1 : ℝ) (1 / 2)) →
        |Real.exp (-1)| < (1 : ℝ) * (1 * Real.exp (-(1 : ℝ) * 2) / δ + (2 / 2) * δ) := by
    rintro δ ⟨hδ0, _⟩
    have he : 0 < Real.exp (-1) := Real.exp_pos (-1)
    have hexp2 : Real.exp (-2 : ℝ) = Real.exp (-1) * Real.exp (-1) := by
      rw [← Real.exp_add]
      norm_num
    have hneg2 : -(1 : ℝ) * 2 = -2 := by norm_num
    rw [Real.abs_exp, hneg2]
    have hrhs : (1 : ℝ) * (1 * Real.exp (-2) / δ + (2 / 2) * δ) = Real.exp (-2) / δ + δ := by
      ring
    rw [hrhs]
    have hmul : Real.exp (-1) * δ < (Real.exp (-2) / δ + δ) * δ := by
      rw [hexp2, add_mul, div_mul_cancel₀ _ hδ0.ne']
      nlinarith [sq_nonneg (Real.exp (-1) - δ), mul_pos he hδ0]
    exact lt_of_mul_lt_mul_right hmul hδ0.le
  have hPartB :
      ∀ t_star : ℝ, 0 ≤ t_star →
        Real.exp (-1) <
          (1 : ℝ) * 1 * (∫ u in (0 : ℝ)..t_star, Real.exp (-(1 : ℝ) * (2 - 1 * u))) +
          1 * 1 * Real.exp (-(1 : ℝ) * t_star) := by
    intro t_star _
    rw [integral_exp_lr 1 1 2 t_star zero_lt_one zero_lt_one]
    have he1 : -(1 : ℝ) * (2 - 1 * t_star) = t_star - 2 := by ring
    have he2 : -(1 : ℝ) * 2 = -2 := by norm_num
    have he3 : -(1 : ℝ) * t_star = -t_star := by ring
    rw [he1, he2, he3]
    have hrhs :
        (1 : ℝ) * 1 * ((1 / (1 * 1)) * (Real.exp (t_star - 2) - Real.exp (-2))) +
          1 * 1 * Real.exp (-t_star) =
        Real.exp (t_star - 2) - Real.exp (-2) + Real.exp (-t_star) := by
      ring
    rw [hrhs]
    have hAMGM_mul :
        2 * Real.exp (-1) * Real.exp t_star ≤
          (Real.exp (t_star - 2) + Real.exp (-t_star)) * Real.exp t_star := by
      have ha : Real.exp (-1) * Real.exp t_star = Real.exp (t_star - 1) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have hb : Real.exp (t_star - 2) * Real.exp t_star =
          Real.exp (t_star - 1) * Real.exp (t_star - 1) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      have hc : Real.exp (-t_star) * Real.exp t_star = 1 := by
        rw [← Real.exp_add]
        simp
      rw [mul_assoc, ha, add_mul, hb, hc]
      nlinarith [sq_nonneg (Real.exp (t_star - 1) - 1)]
    have hAMGM : 2 * Real.exp (-1) ≤ Real.exp (t_star - 2) + Real.exp (-t_star) :=
      le_of_mul_le_mul_right hAMGM_mul (Real.exp_pos t_star)
    have hexp2_lt : Real.exp (-2) < Real.exp (-1) := by
      rw [Real.exp_lt_exp]
      norm_num
    linarith
  have hPartB_fn :
      ∀ r : ℝ, r ∈ Set.Icc (0 : ℝ) 1 →
        0 < Real.exp (-1) ∧
        Real.exp (-1) < ((1 : ℝ) + 1 / (1 * 1)) * Real.exp (-(2 : ℝ) / xi 1 1 1) := by
    intro _ _
    refine ⟨Real.exp_pos (-1), ?_⟩
    have hxi_val : xi 1 1 1 = 2 := by unfold xi; norm_num
    rw [hxi_val]
    have hcoeff : (1 : ℝ) + 1 / (1 * 1) = 2 := by norm_num
    have harg : -(2 : ℝ) / 2 = -1 := by norm_num
    rw [hcoeff, harg]
    linarith [Real.exp_pos (-1)]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num,
    by unfold xi; norm_num,
    by unfold optimalTime; norm_num,
    by unfold optimalTime; norm_num,
    by unfold xi; norm_num,
    by unfold xi; norm_num,
    rfl,
    ⟨by norm_num, le_rfl⟩,
    by norm_num,
    Real.exp_pos (-1),
    hPartA,
    Real.exp_pos (-1),
    hPartB,
    continuousOn_const,
    hPartB_fn⟩

end QIMP.UniformityLPPL
