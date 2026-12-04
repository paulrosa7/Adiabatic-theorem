import LeanProofs.ULMLocalAdiabatic.Spec
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-!
# Formal Proof: Theorem `thm:ulm-local-adiabatic` & Corollary `cor:mixing-rates`
(Volume-Independent Local Adiabatic Theorem for Extensive Drives & All Four Explicit Mixing Regimes)

Proves `QIMP.ULMLocalAdiabatic.target_theorem : TargetProp` and
`QIMP.ULMLocalAdiabatic.hypotheses_satisfiable : WitnessProp` against the locked specification in
`cases/2026_09_ulm_local_adiabatic/Spec.lean`.

## Structure
- Helper lemmas: nonnegativity of `freezeTerm` and `errBound`, logarithmic-to-linear decay limits
  `tendsto_log_rpow_div_id_atTop` and `tendsto_log_pow_div_id_atTop`.
- Part A (`partA_case1`, `partA_case2`, `partA_unified`): Theorem `thm:ulm-local-adiabatic` in both
  long-time (`τ ≤ T * s`) and short-time (`T * s < τ`) regimes and their unified combination.
- Part B (`partB_expMixing`, `partB_stretchedExpMixing`, `partB_polyMixing`,
  `partB_arbitraryMixing`): Corollary `cor:mixing-rates` for exponential, stretched-exponential,
  polynomial/diffusive, and arbitrary vanishing ULM decay envelopes.
- Non-vacuity witness (`hypotheses_satisfiable`): concrete 2D instance with four distinct mixing
  envelopes (including logarithmic sub-polynomial decay `2 / (1 + log (1 + t))`) and full trajectory.
-/

namespace QIMP.ULMLocalAdiabatic

/-! ## Helper Lemmas -/

private lemma freezeTerm_nonneg {d : ℕ} {K_fr v T τ : ℝ}
    (hK : 0 ≤ K_fr) (hv : 0 ≤ v) (hT : 0 < T) (hτ : 0 ≤ τ) :
    0 ≤ freezeTerm d K_fr v T τ := by
  unfold freezeTerm
  positivity

private lemma errBound_nonneg {d : ℕ} {K_fr v T τ : ℝ} {phi : ℝ → ℝ}
    (hK : 0 ≤ K_fr) (hv : 0 ≤ v) (hT : 0 < T) (hτ : 0 ≤ τ) (hphi : IsULMDecay phi) :
    0 ≤ errBound d K_fr v phi T τ := by
  unfold errBound
  have hfr : 0 ≤ freezeTerm d K_fr v T τ := freezeTerm_nonneg hK hv hT hτ
  have hp : 0 ≤ phi τ := hphi.2 τ hτ
  linarith

private lemma tendsto_log_rpow_div_id_atTop (r : ℝ) :
    Filter.Tendsto (fun T : ℝ => (Real.log T) ^ r / T) Filter.atTop (nhds (0 : ℝ)) := by
  have h := (isLittleO_log_rpow_rpow_atTop r one_pos).tendsto_div_nhds_zero
  simpa only [Real.rpow_one] using h

private lemma tendsto_log_pow_div_id_atTop (n : ℕ) :
    Filter.Tendsto (fun T : ℝ => (Real.log T) ^ n / T) Filter.atTop (nhds (0 : ℝ)) := by
  simpa only [one_mul, add_zero] using
    Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) (0 : ℝ) n one_ne_zero

/-! ## Part A: Theorem `thm:ulm-local-adiabatic` -/

private theorem partA_case1 : PartA_Case1 := by
  intro d K_fr v T τ s Δ t₁ t₂ t₃ phi _hK _hv hT hτ _hs _hphi hτTs
  dsimp only
  intro hΔ ht₁ ht₂ ht₃
  have hdiv_pos : 0 < τ / T := div_pos hτ hT
  have hdiv_le : τ / T ≤ s := (div_le_iff₀ hT).2 (by linarith [mul_comm T s])
  have hu_mem : s - τ / T ∈ Set.Icc (0 : ℝ) s := ⟨by linarith, by linarith⟩
  have hsub_eq : s - (s - τ / T) = τ / T := by ring
  have habs : |s - (s - τ / T)| = τ / T := by
    rw [hsub_eq, abs_of_pos hdiv_pos]
  have ht₃_eq : 2 * K_fr * (τ / T) * τ * (1 + v * τ) ^ d = 2 * freezeTerm d K_fr v T τ := by
    unfold freezeTerm
    ring
  rw [habs, ht₃_eq] at ht₃
  refine ⟨hu_mem, ?_⟩
  unfold errBound
  linarith

private theorem partA_case2 : PartA_Case2 := by
  intro d K_fr v T τ s Δ t₁' t₂' phi hK hv hT hτ hs hphi hTsτ
  dsimp only
  intro hΔ ht₁' ht₂'
  have hs0 : 0 ≤ s := hs.1
  have hτ'_nn : 0 ≤ T * s := mul_nonneg hT.le hs0
  have hτ'_le : T * s ≤ τ := hTsτ.le
  have hfr_le : freezeTerm d K_fr v T (T * s) ≤ freezeTerm d K_fr v T τ := by
    unfold freezeTerm
    gcongr
  have habs : |s - 0| = s := by
    rw [sub_zero, abs_of_nonneg hs0]
  have hs_le : s ≤ τ / T := (le_div_iff₀ hT).2 (by linarith [mul_comm s T])
  have ht₂'_part : 2 * K_fr * |s - 0| * τ * (1 + v * τ) ^ d ≤ 2 * freezeTerm d K_fr v T τ := by
    rw [habs]
    have h1 : 2 * K_fr * s * τ * (1 + v * τ) ^ d ≤
        2 * K_fr * (τ / T) * τ * (1 + v * τ) ^ d := by
      gcongr
    have h2 : 2 * K_fr * (τ / T) * τ * (1 + v * τ) ^ d = 2 * freezeTerm d K_fr v T τ := by
      unfold freezeTerm
      ring
    linarith
  have hphi_nn : 0 ≤ phi τ := hphi.2 τ hτ.le
  refine ⟨⟨hτ'_nn, hTsτ⟩, ?_⟩
  unfold errBound
  linarith

private theorem partA_unified : PartA_Unified := by
  intro d K_fr v T τ phi Δ hK hv hT hτ hphi hdec s hs
  obtain ⟨h1, h2⟩ := hdec s hs
  by_cases h : τ ≤ T * s
  · obtain ⟨t₁, t₂, t₃, hΔ, ht₁, ht₂, ht₃⟩ := h1 h
    exact (partA_case1 d K_fr v T τ s (Δ s) t₁ t₂ t₃ phi hK hv hT hτ hs hphi h hΔ ht₁ ht₂ ht₃).2
  · have hlt : T * s < τ := lt_of_not_ge h
    obtain ⟨t₁', t₂', hΔ, ht₁', ht₂'⟩ := h2 hlt
    exact (partA_case2 d K_fr v T τ s (Δ s) t₁' t₂' phi hK hv hT hτ hs hphi hlt hΔ ht₁' ht₂').2

/-! ## Part B: Corollary `cor:mixing-rates` (All Four Explicit Mixing Regimes) -/

private theorem partB_expMixing : PartB_ExpMixing := by
  intro d K_fr v C_A lam hK hv hCA hlam
  have hdecay : IsULMDecay (expMix C_A lam) := by
    refine ⟨?_, ?_⟩
    · intro x _ y _ hxy
      unfold expMix
      have hexp : -lam * y ≤ -lam * x := by nlinarith
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hexp) hCA.le
    · intro t _
      unfold expMix
      positivity
  have hbound : ∀ T : ℝ, Real.exp 1 ≤ T →
      let τ : ℝ := Real.log T / lam
      0 < τ ∧
      errBound d K_fr v (expMix C_A lam) T τ ≤
        (3 * K_fr * (1 + v / lam) ^ d / lam ^ 2 + 2 * C_A) *
          ((Real.log T) ^ (d + 2) / T) := by
    intro T hT
    dsimp only
    have hT_pos : 0 < T := (Real.exp_pos 1).trans_le hT
    have hlog_ge : 1 ≤ Real.log T := (Real.le_log_iff_exp_le hT_pos).2 hT
    have hlog_pos : 0 < Real.log T := zero_lt_one.trans_le hlog_ge
    have hτ_pos : 0 < Real.log T / lam := div_pos hlog_pos hlam
    refine ⟨hτ_pos, ?_⟩
    have hlin : 1 + v * (Real.log T / lam) ≤ (1 + v / lam) * Real.log T := by
      have heq : (1 + v / lam) * Real.log T = Real.log T + v * (Real.log T / lam) := by ring
      linarith
    have hfr : 3 * freezeTerm d K_fr v T (Real.log T / lam) ≤
        (3 * K_fr * (1 + v / lam) ^ d / lam ^ 2) * ((Real.log T) ^ (d + 2) / T) := by
      unfold freezeTerm
      calc
        3 * (K_fr * ((Real.log T / lam) ^ 2 * (1 + v * (Real.log T / lam)) ^ d / T))
            ≤ 3 * (K_fr * ((Real.log T / lam) ^ 2 * ((1 + v / lam) * Real.log T) ^ d / T)) := by
              gcongr
        _ = (3 * K_fr * (1 + v / lam) ^ d / lam ^ 2) * ((Real.log T) ^ (d + 2) / T) := by
              rw [mul_pow, div_pow, pow_add]
              ring
    have harg : -lam * (Real.log T / lam) = -Real.log T := by
      field_simp [hlam.ne']
      ring
    have hexp : Real.exp (-lam * (Real.log T / lam)) = 1 / T := by
      rw [harg, Real.exp_neg, Real.exp_log hT_pos, one_div]
    have hlog_pow : (1 : ℝ) ≤ (Real.log T) ^ (d + 2) := by
      rw [← Real.rpow_natCast]
      exact Real.one_le_rpow hlog_ge (Nat.cast_nonneg _)
    have hmix : 2 * expMix C_A lam (Real.log T / lam) ≤
        2 * C_A * ((Real.log T) ^ (d + 2) / T) := by
      unfold expMix
      rw [hexp]
      have hdiv : 1 / T ≤ (Real.log T) ^ (d + 2) / T :=
        div_le_div_of_nonneg_right hlog_pow hT_pos.le
      nlinarith
    unfold errBound
    rw [add_mul]
    linarith
  refine ⟨hdecay, hbound, ?_⟩
  set C : ℝ := 3 * K_fr * (1 + v / lam) ^ d / lam ^ 2 + 2 * C_A
  have hh : Filter.Tendsto (fun T : ℝ => C * ((Real.log T) ^ (d + 2) / T))
      Filter.atTop (nhds (0 : ℝ)) := by
    simpa only [mul_zero] using (tendsto_log_pow_div_id_atTop (d + 2)).const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (Real.exp 1)] with T hT
    have hT_pos : 0 < T := (Real.exp_pos 1).trans_le hT
    have hτ_pos : 0 < Real.log T / lam := (hbound T hT).1
    exact errBound_nonneg hK hv hT_pos hτ_pos.le hdecay
  · filter_upwards [Filter.eventually_ge_atTop (Real.exp 1)] with T hT
    exact (hbound T hT).2

private theorem partB_stretchedExpMixing : PartB_StretchedExpMixing := by
  intro d K_fr v C_A c β hK hv hCA hc hβ0 _hβ1
  have hdecay : IsULMDecay (stretchedExpMix C_A c β) := by
    refine ⟨?_, ?_⟩
    · intro x hx y _ hxy
      have hx0 : 0 ≤ x := hx
      unfold stretchedExpMix
      have hpow : x ^ β ≤ y ^ β := Real.rpow_le_rpow hx0 hxy hβ0.le
      have hexp : -c * y ^ β ≤ -c * x ^ β := by nlinarith
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hexp) hCA.le
    · intro t _
      unfold stretchedExpMix
      positivity
  have hbound : ∀ T : ℝ, Real.exp (max c 1) ≤ T →
      let τ : ℝ := (Real.log T / c) ^ (1 / β)
      0 < τ ∧
      errBound d K_fr v (stretchedExpMix C_A c β) T τ ≤
        (3 * K_fr * (1 + v) ^ d / c ^ (((d : ℝ) + 2) / β) + 2 * C_A) *
          ((Real.log T) ^ (((d : ℝ) + 2) / β) / T) := by
    intro T hT
    dsimp only
    have hT_pos : 0 < T := (Real.exp_pos (max c 1)).trans_le hT
    have hlog_max : max c 1 ≤ Real.log T := (Real.le_log_iff_exp_le hT_pos).2 hT
    have hlog_ge_c : c ≤ Real.log T := (le_max_left c 1).trans hlog_max
    have hlog_ge_one : 1 ≤ Real.log T := (le_max_right c 1).trans hlog_max
    have hlog_pos : 0 < Real.log T := zero_lt_one.trans_le hlog_ge_one
    have hdiv_ge_one : 1 ≤ Real.log T / c := (one_le_div hc).2 hlog_ge_c
    have hdiv_pos : 0 < Real.log T / c := zero_lt_one.trans_le hdiv_ge_one
    set τ : ℝ := (Real.log T / c) ^ (1 / β)
    have hτ_ge_one : 1 ≤ τ := Real.one_le_rpow hdiv_ge_one (by positivity)
    have hτ_pos : 0 < τ := zero_lt_one.trans_le hτ_ge_one
    refine ⟨hτ_pos, ?_⟩
    have hlin : 1 + v * τ ≤ (1 + v) * τ := by nlinarith
    have hτ_pow : τ ^ (d + 2) =
        (Real.log T) ^ (((d : ℝ) + 2) / β) / c ^ (((d : ℝ) + 2) / β) := by
      calc
        τ ^ (d + 2) = ((Real.log T / c) ^ (1 / β)) ^ ((d + 2 : ℕ) : ℝ) := by
          rw [Real.rpow_natCast]
        _ = (Real.log T / c) ^ ((1 / β) * ((d + 2 : ℕ) : ℝ)) := by
          rw [← Real.rpow_mul hdiv_pos.le]
        _ = (Real.log T / c) ^ (((d : ℝ) + 2) / β) := by
          congr 1
          push_cast
          ring
        _ = (Real.log T) ^ (((d : ℝ) + 2) / β) / c ^ (((d : ℝ) + 2) / β) := by
          rw [Real.div_rpow hlog_pos.le hc.le]
    have hfr : 3 * freezeTerm d K_fr v T τ ≤
        (3 * K_fr * (1 + v) ^ d / c ^ (((d : ℝ) + 2) / β)) *
          ((Real.log T) ^ (((d : ℝ) + 2) / β) / T) := by
      unfold freezeTerm
      calc
        3 * (K_fr * (τ ^ 2 * (1 + v * τ) ^ d / T))
            ≤ 3 * (K_fr * (τ ^ 2 * ((1 + v) * τ) ^ d / T)) := by
              gcongr
        _ = 3 * (K_fr * ((1 + v) ^ d * τ ^ (d + 2) / T)) := by
              rw [mul_pow, pow_add]
              ring
        _ = 3 * (K_fr * ((1 + v) ^ d *
              ((Real.log T) ^ (((d : ℝ) + 2) / β) / c ^ (((d : ℝ) + 2) / β)) / T)) := by
              rw [hτ_pow]
        _ = (3 * K_fr * (1 + v) ^ d / c ^ (((d : ℝ) + 2) / β)) *
              ((Real.log T) ^ (((d : ℝ) + 2) / β) / T) := by ring
    have hτ_β : τ ^ β = Real.log T / c := by
      calc
        τ ^ β = ((Real.log T / c) ^ (1 / β)) ^ β := rfl
        _ = (Real.log T / c) ^ ((1 / β) * β) := by rw [← Real.rpow_mul hdiv_pos.le]
        _ = (Real.log T / c) ^ (1 : ℝ) := by rw [one_div, inv_mul_cancel₀ hβ0.ne']
        _ = Real.log T / c := Real.rpow_one _
    have harg : -c * τ ^ β = -Real.log T := by
      rw [hτ_β]
      field_simp [hc.ne']
      ring
    have hexp : Real.exp (-c * τ ^ β) = 1 / T := by
      rw [harg, Real.exp_neg, Real.exp_log hT_pos, one_div]
    have hlog_pow : (1 : ℝ) ≤ (Real.log T) ^ (((d : ℝ) + 2) / β) :=
      Real.one_le_rpow hlog_ge_one (by positivity)
    have hmix : 2 * stretchedExpMix C_A c β τ ≤
        2 * C_A * ((Real.log T) ^ (((d : ℝ) + 2) / β) / T) := by
      unfold stretchedExpMix
      rw [hexp]
      have hdiv : 1 / T ≤ (Real.log T) ^ (((d : ℝ) + 2) / β) / T :=
        div_le_div_of_nonneg_right hlog_pow hT_pos.le
      nlinarith
    unfold errBound
    rw [add_mul]
    linarith
  refine ⟨hdecay, hbound, ?_⟩
  set C : ℝ := 3 * K_fr * (1 + v) ^ d / c ^ (((d : ℝ) + 2) / β) + 2 * C_A
  have hh : Filter.Tendsto (fun T : ℝ => C * ((Real.log T) ^ (((d : ℝ) + 2) / β) / T))
      Filter.atTop (nhds (0 : ℝ)) := by
    simpa only [mul_zero] using
      (tendsto_log_rpow_div_id_atTop (((d : ℝ) + 2) / β)).const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (Real.exp (max c 1))] with T hT
    have hT_pos : 0 < T := (Real.exp_pos (max c 1)).trans_le hT
    have hτ_pos : 0 < (Real.log T / c) ^ (1 / β) := (hbound T hT).1
    exact errBound_nonneg hK hv hT_pos hτ_pos.le hdecay
  · filter_upwards [Filter.eventually_ge_atTop (Real.exp (max c 1))] with T hT
    exact (hbound T hT).2

private theorem partB_polyMixing : PartB_PolyMixing := by
  intro d K_fr v C_A α hK hv hCA hα
  have hdecay : IsULMDecay (polyMix C_A α) := by
    refine ⟨?_, ?_⟩
    · intro x hx y _ hxy
      have hx0 : 0 ≤ x := hx
      unfold polyMix
      have hpow : (1 + y) ^ (-α) ≤ (1 + x) ^ (-α) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
      exact mul_le_mul_of_nonneg_left hpow hCA.le
    · intro t ht
      unfold polyMix
      have h1t : 0 < 1 + t := by linarith
      positivity
  have hbound : ∀ T : ℝ, 1 ≤ T →
      let τ : ℝ := T ^ (1 / (α + ((d : ℝ) + 2)))
      0 < τ ∧
      errBound d K_fr v (polyMix C_A α) T τ ≤
        (3 * K_fr * (1 + v) ^ d + 2 * C_A) *
          T ^ (-(α / (α + ((d : ℝ) + 2)))) := by
    intro T hT
    dsimp only
    have hT_pos : 0 < T := zero_lt_one.trans_le hT
    set τ : ℝ := T ^ (1 / (α + ((d : ℝ) + 2)))
    have hτ_ge_one : 1 ≤ τ := Real.one_le_rpow hT (by positivity)
    have hτ_pos : 0 < τ := zero_lt_one.trans_le hτ_ge_one
    refine ⟨hτ_pos, ?_⟩
    have hlin : 1 + v * τ ≤ (1 + v) * τ := by nlinarith
    have hτ_div : τ ^ (d + 2) / T = T ^ (-(α / (α + ((d : ℝ) + 2)))) := by
      calc
        τ ^ (d + 2) / T
            = (T ^ (1 / (α + ((d : ℝ) + 2)))) ^ ((d + 2 : ℕ) : ℝ) / T ^ (1 : ℝ) := by
              rw [Real.rpow_natCast, Real.rpow_one]
        _ = T ^ ((1 / (α + ((d : ℝ) + 2))) * ((d + 2 : ℕ) : ℝ)) / T ^ (1 : ℝ) := by
              rw [← Real.rpow_mul hT_pos.le]
        _ = T ^ ((1 / (α + ((d : ℝ) + 2))) * ((d + 2 : ℕ) : ℝ) - 1) := by
              rw [← Real.rpow_sub hT_pos]
        _ = T ^ (-(α / (α + ((d : ℝ) + 2)))) := by
              congr 1
              have hDne : α + ((d : ℝ) + 2) ≠ 0 := by positivity
              push_cast
              field_simp [hDne]
    have hfr : 3 * freezeTerm d K_fr v T τ ≤
        (3 * K_fr * (1 + v) ^ d) * T ^ (-(α / (α + ((d : ℝ) + 2)))) := by
      unfold freezeTerm
      calc
        3 * (K_fr * (τ ^ 2 * (1 + v * τ) ^ d / T))
            ≤ 3 * (K_fr * (τ ^ 2 * ((1 + v) * τ) ^ d / T)) := by
              gcongr
        _ = (3 * K_fr * (1 + v) ^ d) * (τ ^ (d + 2) / T) := by
              rw [mul_pow, pow_add]
              ring
        _ = (3 * K_fr * (1 + v) ^ d) * T ^ (-(α / (α + ((d : ℝ) + 2)))) := by
              rw [hτ_div]
    have hmix : 2 * polyMix C_A α τ ≤
        2 * C_A * T ^ (-(α / (α + ((d : ℝ) + 2)))) := by
      unfold polyMix
      have h1 : (1 + τ) ^ (-α) ≤ τ ^ (-α) :=
        Real.rpow_le_rpow_of_nonpos hτ_pos (by linarith) (by linarith)
      have h2 : τ ^ (-α) = T ^ (-(α / (α + ((d : ℝ) + 2)))) := by
        calc
          τ ^ (-α) = (T ^ (1 / (α + ((d : ℝ) + 2)))) ^ (-α) := rfl
          _ = T ^ ((1 / (α + ((d : ℝ) + 2))) * (-α)) := by rw [← Real.rpow_mul hT_pos.le]
          _ = T ^ (-(α / (α + ((d : ℝ) + 2)))) := by
            congr 1
            ring
      rw [h2] at h1
      nlinarith
    unfold errBound
    rw [add_mul]
    linarith
  refine ⟨hdecay, hbound, ?_⟩
  set C : ℝ := 3 * K_fr * (1 + v) ^ d + 2 * C_A
  have hexp_pos : 0 < α / (α + ((d : ℝ) + 2)) := by positivity
  have hh : Filter.Tendsto (fun T : ℝ => C * T ^ (-(α / (α + ((d : ℝ) + 2)))))
      Filter.atTop (nhds (0 : ℝ)) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop hexp_pos).const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with T hT
    have hT_pos : 0 < T := zero_lt_one.trans_le hT
    have hτ_pos : 0 < T ^ (1 / (α + ((d : ℝ) + 2))) := (hbound T hT).1
    exact errBound_nonneg hK hv hT_pos hτ_pos.le hdecay
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with T hT
    exact (hbound T hT).2

private theorem partB_arbitraryMixing : PartB_ArbitraryMixing := by
  intro d K_fr v phi hK hv hphi hphi_lim
  refine ⟨fun T hT => Real.rpow_pos_of_pos (zero_lt_one.trans_le hT) _, ?_⟩
  set p : ℝ := 1 / (2 * ((d : ℝ) + 2))
  have hp : 0 < p := by positivity
  have h1 : Filter.Tendsto
      (fun T : ℝ => (3 * K_fr * (1 + v) ^ d) * T ^ (-(1 / 2 : ℝ)))
      Filter.atTop (nhds (0 : ℝ)) := by
    simpa only [mul_zero] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul
        (3 * K_fr * (1 + v) ^ d)
  have hτ_top : Filter.Tendsto (fun T : ℝ => T ^ p) Filter.atTop Filter.atTop :=
    tendsto_rpow_atTop hp
  have h2 : Filter.Tendsto (fun T : ℝ => 2 * phi (T ^ p)) Filter.atTop (nhds (0 : ℝ)) := by
    simpa only [mul_zero] using (hphi_lim.comp hτ_top).const_mul 2
  have hh : Filter.Tendsto
      (fun T : ℝ => (3 * K_fr * (1 + v) ^ d) * T ^ (-(1 / 2 : ℝ)) + 2 * phi (T ^ p))
      Filter.atTop (nhds (0 : ℝ)) := by
    simpa only [add_zero] using h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with T hT
    have hT_pos : 0 < T := zero_lt_one.trans_le hT
    have hτ_pos : 0 < T ^ p := Real.rpow_pos_of_pos hT_pos p
    exact errBound_nonneg hK hv hT_pos hτ_pos.le hphi
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with T hT
    have hT_pos : 0 < T := zero_lt_one.trans_le hT
    set τ : ℝ := T ^ p
    have hτ_ge_one : 1 ≤ τ := Real.one_le_rpow hT hp.le
    have hτ_pos : 0 < τ := zero_lt_one.trans_le hτ_ge_one
    have hlin : 1 + v * τ ≤ (1 + v) * τ := by nlinarith
    have hτ_div : τ ^ (d + 2) / T = T ^ (-(1 / 2 : ℝ)) := by
      calc
        τ ^ (d + 2) / T = (T ^ p) ^ ((d + 2 : ℕ) : ℝ) / T ^ (1 : ℝ) := by
          rw [Real.rpow_natCast, Real.rpow_one]
        _ = T ^ (p * ((d + 2 : ℕ) : ℝ)) / T ^ (1 : ℝ) := by
          rw [← Real.rpow_mul hT_pos.le]
        _ = T ^ (p * ((d + 2 : ℕ) : ℝ) - 1) := by
          rw [← Real.rpow_sub hT_pos]
        _ = T ^ (-(1 / 2 : ℝ)) := by
          congr 1
          have hd2 : (d : ℝ) + 2 ≠ 0 := by positivity
          change (1 / (2 * ((d : ℝ) + 2))) * ((d + 2 : ℕ) : ℝ) - 1 = -(1 / 2 : ℝ)
          push_cast
          field_simp [hd2]
          ring
    have hfr : 3 * freezeTerm d K_fr v T τ ≤
        (3 * K_fr * (1 + v) ^ d) * T ^ (-(1 / 2 : ℝ)) := by
      unfold freezeTerm
      calc
        3 * (K_fr * (τ ^ 2 * (1 + v * τ) ^ d / T))
            ≤ 3 * (K_fr * (τ ^ 2 * ((1 + v) * τ) ^ d / T)) := by
              gcongr
        _ = (3 * K_fr * (1 + v) ^ d) * (τ ^ (d + 2) / T) := by
              rw [mul_pow, pow_add]
              ring
        _ = (3 * K_fr * (1 + v) ^ d) * T ^ (-(1 / 2 : ℝ)) := by
              rw [hτ_div]
    unfold errBound
    linarith

/-! ## Main Locked Theorems -/

theorem target_theorem : TargetProp :=
  ⟨partA_case1,
   partA_case2,
   partA_unified,
   partB_expMixing,
   partB_stretchedExpMixing,
   partB_polyMixing,
   partB_arbitraryMixing⟩

theorem hypotheses_satisfiable : WitnessProp := by
  have hexp1_le_4 : Real.exp 1 ≤ (4 : ℝ) := by
    linarith [Real.exp_one_lt_d9]
  have hexp_max_le_4 : Real.exp (max (1 : ℝ) 1) ≤ (4 : ℝ) := by
    rw [max_self]
    exact hexp1_le_4
  have hfr_eq : freezeTerm 2 1 1 4 1 = 1 := by
    unfold freezeTerm
    norm_num
  have hphi_exp_decay : IsULMDecay (expMix 1 1) :=
    (partB_expMixing 2 1 1 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  have hphi_exp_lim : Filter.Tendsto (expMix 1 1) Filter.atTop (nhds (0 : ℝ)) := by
    refine Real.tendsto_exp_neg_atTop_nhds_zero.congr fun t => ?_
    unfold expMix
    simp
  have hphi_exp_pos : 0 < expMix 1 1 1 := by
    unfold expMix
    positivity
  have hphi_str_decay : IsULMDecay (stretchedExpMix 1 1 (1 / 2)) :=
    (partB_stretchedExpMixing 2 1 1 1 1 (1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  have hphi_str_lim : Filter.Tendsto (stretchedExpMix 1 1 (1 / 2)) Filter.atTop (nhds (0 : ℝ)) := by
    refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2))).congr fun t => ?_
    unfold stretchedExpMix
    simp
  have hphi_str_pos : 0 < stretchedExpMix 1 1 (1 / 2) 1 := by
    unfold stretchedExpMix
    positivity
  have hadd1 : Filter.Tendsto (fun t : ℝ => 1 + t) Filter.atTop Filter.atTop := by
    refine (Filter.tendsto_atTop_add_const_right Filter.atTop (1 : ℝ) Filter.tendsto_id).congr
      fun t => add_comm t 1
  have hphi_poly_decay : IsULMDecay (polyMix 1 1) :=
    (partB_polyMixing 2 1 1 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  have hphi_poly_lim : Filter.Tendsto (polyMix 1 1) Filter.atTop (nhds (0 : ℝ)) := by
    refine ((tendsto_rpow_neg_atTop one_pos).comp hadd1).congr fun t => ?_
    unfold polyMix
    simp
  have hphi_poly_pos : 0 < polyMix 1 1 1 := by
    unfold polyMix
    have h11 : (0 : ℝ) < 1 + 1 := by norm_num
    positivity
  have hphi_arb_decay : IsULMDecay (fun t : ℝ => 2 / (1 + Real.log (1 + t))) := by
    refine ⟨?_, ?_⟩
    · intro x hx y _ hxy
      have hx0 : 0 ≤ x := hx
      have h1x_ge : (1 : ℝ) ≤ 1 + x := by linarith
      have h1x_pos : (0 : ℝ) < 1 + x := by linarith
      have hlog_nn : 0 ≤ Real.log (1 + x) := Real.log_nonneg h1x_ge
      have hden_pos : 0 < 1 + Real.log (1 + x) := by linarith
      have hlog_le : Real.log (1 + x) ≤ Real.log (1 + y) :=
        Real.log_le_log h1x_pos (by linarith)
      have hden_le : 1 + Real.log (1 + x) ≤ 1 + Real.log (1 + y) := by linarith
      exact div_le_div_of_nonneg_left (by norm_num) hden_pos hden_le
    · intro t ht
      have hlog_nn : 0 ≤ Real.log (1 + t) := Real.log_nonneg (by linarith)
      positivity
  have hphi_arb_lim : Filter.Tendsto (fun t : ℝ => 2 / (1 + Real.log (1 + t)))
      Filter.atTop (nhds (0 : ℝ)) := by
    have hlog_top : Filter.Tendsto (fun t : ℝ => Real.log (1 + t))
        Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp hadd1
    have hden_top : Filter.Tendsto (fun t : ℝ => 1 + Real.log (1 + t))
        Filter.atTop Filter.atTop := by
      refine (Filter.tendsto_atTop_add_const_right Filter.atTop (1 : ℝ) hlog_top).congr
        fun t => add_comm _ 1
    exact hden_top.const_div_atTop 2
  have hphi_arb_pos : 0 < 2 / (1 + Real.log (1 + (1 : ℝ))) := by
    have hlog_nn : 0 ≤ Real.log (1 + (1 : ℝ)) := Real.log_nonneg (by norm_num)
    positivity
  have hne_exp : (fun t : ℝ => 2 / (1 + Real.log (1 + t))) ≠ expMix 1 1 := by
    intro h
    have h0 := congrFun h 0
    unfold expMix at h0
    simp at h0
  have hne_str : (fun t : ℝ => 2 / (1 + Real.log (1 + t))) ≠ stretchedExpMix 1 1 (1 / 2) := by
    intro h
    have h0 := congrFun h 0
    unfold stretchedExpMix at h0
    rw [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] at h0
    simp at h0
  have hne_poly : (fun t : ℝ => 2 / (1 + Real.log (1 + t))) ≠ polyMix 1 1 := by
    intro h
    have h0 := congrFun h 0
    unfold polyMix at h0
    simp at h0
  have hcase1 :
      let u : ℝ := (1 : ℝ) - 1 / 4
      u ∈ Set.Icc (0 : ℝ) 1 ∧
      0 < (1 : ℝ) ∧
      0 < (1 : ℝ) ∧
      0 < expMix 1 1 1 ∧
      0 < (2 : ℝ) ∧
      |(1 : ℝ)| ≤ |(1 : ℝ)| + |expMix 1 1 1| + |(2 : ℝ)| ∧
      |(1 : ℝ)| ≤ freezeTerm 2 1 1 4 1 ∧
      |expMix 1 1 1| ≤ expMix 1 1 1 ∧
      |(2 : ℝ)| ≤ 2 * 1 * |(1 : ℝ) - u| * 1 * (1 + 1 * 1) ^ 2 + expMix 1 1 1 := by
    dsimp only
    refine ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, hphi_exp_pos, by norm_num,
      ?_, ?_, ?_, ?_⟩
    · rw [abs_of_pos hphi_exp_pos]
      norm_num
      linarith
    · rw [hfr_eq]
      norm_num
    · rw [abs_of_pos hphi_exp_pos]
    · have hsub : |(1 : ℝ) - (1 - 1 / 4)| = 1 / 4 := by norm_num
      rw [hsub]
      norm_num
      linarith
  have hcase2 :
      let τ' : ℝ := (4 : ℝ) * (1 / 8)
      0 < τ' ∧
      τ' < 1 ∧
      0 < (1 : ℝ) ∧
      0 < (9 / 64 : ℝ) ∧
      0 < (1 : ℝ) ∧
      |(1 : ℝ)| ≤ |(9 / 64 : ℝ)| + |(1 : ℝ)| ∧
      |(9 / 64 : ℝ)| ≤ freezeTerm 2 1 1 4 τ' ∧
      |(1 : ℝ)| ≤ 2 * 1 * |(1 / 8 : ℝ) - 0| * 1 * (1 + 1 * 1) ^ 2 + expMix 1 1 1 := by
    dsimp only
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, ?_, ?_⟩
    · unfold freezeTerm
      rw [abs_of_pos (by norm_num)]
      norm_num
    · have hsub : |(1 / 8 : ℝ) - 0| = 1 / 8 := by norm_num
      rw [hsub]
      norm_num
      linarith
  have hunif : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasULMDecomposition 2 1 1 4 1 s (expMix 1 1 1) (expMix 1 1) := by
    intro s hs
    have hs0 : 0 ≤ s := hs.1
    refine ⟨?_, ?_⟩
    · intro _
      dsimp only
      refine ⟨0, expMix 1 1 1, 0, ?_, ?_, ?_, ?_⟩
      · simp
      · rw [abs_zero, hfr_eq]
        norm_num
      · rw [abs_of_pos hphi_exp_pos]
      · rw [abs_zero]
        positivity
    · intro _
      dsimp only
      refine ⟨0, expMix 1 1 1, ?_, ?_, ?_⟩
      · simp
      · rw [abs_zero]
        exact freezeTerm_nonneg (by norm_num) (by norm_num) (by norm_num) (by linarith)
      · rw [abs_of_pos hphi_exp_pos]
        have hnonneg : 0 ≤ 2 * (1 : ℝ) * |s - 0| * 1 * (1 + 1 * 1) ^ 2 := by positivity
        linarith
  exact ⟨2, 1, 1, 1, 1, 1, 1 / 2, 1, 4, 1, 1 / 8, 1,
    1, 1, expMix 1 1 1, 2,
    1, 9 / 64, 1,
    expMix 1 1, stretchedExpMix 1 1 (1 / 2), polyMix 1 1,
    (fun t : ℝ => 2 / (1 + Real.log (1 + t))), (fun _ : ℝ => expMix 1 1 1),
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    hexp1_le_4, hexp_max_le_4, by norm_num, hfr_eq,
    rfl, rfl, rfl,
    hphi_exp_decay, hphi_exp_lim, hphi_exp_pos,
    hphi_str_decay, hphi_str_lim, hphi_str_pos,
    hphi_poly_decay, hphi_poly_lim, hphi_poly_pos,
    hphi_arb_decay, hphi_arb_lim, hphi_arb_pos,
    hne_exp, hne_str, hne_poly,
    by norm_num, hcase1,
    by norm_num, hcase2,
    hunif, hphi_exp_pos, hphi_exp_pos⟩

end QIMP.ULMLocalAdiabatic
