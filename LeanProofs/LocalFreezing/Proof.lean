import LeanProofs.LocalFreezing.Spec
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Proof of Locked Specification: Lemma `lem:local-freezing`
(Local Freezing and Static Comparison of Driven Lindblad Dynamics)

Proves `QIMP.LocalFreezing.target_theorem : TargetProp` (Parts 1–4) and
`QIMP.LocalFreezing.hypotheses_satisfiable : WitnessProp` using only standard
foundational axioms and Mathlib v4.16.0.
-/

namespace QIMP.LocalFreezing

open MeasureTheory intervalIntegral

/-! ### Part 1: Shell-Series Summability, Nonnegativity, and Positivity of `C_fr` -/

private lemma shellTerm_pos (d : ℕ) (μ : ℝ) (k : ℕ) :
    0 < shellTerm d μ k := by
  unfold shellTerm
  have hbase : (0 : ℝ) < 1 + (k + 1 : ℝ) := by positivity
  exact mul_pos (pow_pos hbase d) (Real.exp_pos (-μ * (k : ℝ)))

private lemma summable_shellTerm (d : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    Summable (shellTerm d μ) := by
  set r : ℝ := Real.exp (-μ)
  have hr_pos : 0 < r := Real.exp_pos (-μ)
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hμ)
  have hr_norm : ‖r‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos hr_pos]
    exact hr_lt
  have h1 : Summable (fun n : ℕ ↦ (n : ℝ) ^ d * r ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one d hr_norm
  have h2 : Summable (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) ^ d * r ^ (k + 2)) :=
    (summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ) ^ d * r ^ n) 2).mpr h1
  have h3 : Summable (fun k : ℕ ↦ (r ^ 2)⁻¹ * (((k + 2 : ℕ) : ℝ) ^ d * r ^ (k + 2))) :=
    Summable.mul_left ((r ^ 2)⁻¹) h2
  have heq :
      (fun k : ℕ ↦ (r ^ 2)⁻¹ * (((k + 2 : ℕ) : ℝ) ^ d * r ^ (k + 2))) = shellTerm d μ := by
    funext k
    unfold shellTerm
    have hcast : ((k + 2 : ℕ) : ℝ) = 1 + (k + 1 : ℝ) := by
      push_cast
      ring
    have hexp : r ^ k = Real.exp (-μ * (k : ℝ)) := by
      dsimp only [r]
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    have hr2_ne : r ^ 2 ≠ 0 := pow_ne_zero 2 hr_pos.ne'
    rw [hcast, pow_add, ← hexp]
    calc
      (r ^ 2)⁻¹ * ((1 + (k + 1 : ℝ)) ^ d * (r ^ k * r ^ 2))
          = ((1 + (k + 1 : ℝ)) ^ d * r ^ k) * (r ^ 2 * (r ^ 2)⁻¹) := by ring
      _ = ((1 + (k + 1 : ℝ)) ^ d * r ^ k) * 1 := by rw [mul_inv_cancel₀ hr2_ne]
      _ = (1 + (k + 1 : ℝ)) ^ d * r ^ k := mul_one _
  exact heq ▸ h3

private lemma shellSeries_nonneg (d : ℕ) (μ : ℝ) :
    0 ≤ ∑' k : ℕ, shellTerm d μ k :=
  tsum_nonneg fun k ↦ (shellTerm_pos d μ k).le

private lemma C_fr_pos (d : ℕ) {κ C_LR μ : ℝ}
    (hκ : 0 < κ) (hCLR : 0 ≤ C_LR) (_hμ : 0 < μ) :
    0 < C_fr d κ C_LR μ := by
  unfold C_fr
  have hsum : 0 ≤ ∑' k : ℕ, shellTerm d μ k := shellSeries_nonneg d μ
  have hfac1 : 0 < κ * (2 : ℝ) ^ d / 2 :=
    div_pos (mul_pos hκ (pow_pos (by norm_num : (0 : ℝ) < 2) d)) (by norm_num : (0 : ℝ) < 2)
  have hfac2 : 0 < 1 + C_LR * (∑' k : ℕ, shellTerm d μ k) := by
    have hprod : 0 ≤ C_LR * (∑' k : ℕ, shellTerm d μ k) := mul_nonneg hCLR hsum
    linarith
  exact mul_pos hfac1 hfac2

private lemma part1_shellSeriesProperties : ShellSeriesProperties := by
  intro d κ C_LR μ hκ hCLR hμ
  exact ⟨summable_shellTerm d hμ, shellSeries_nonneg d μ, C_fr_pos d hκ hCLR hμ⟩

/-! ### Part 2: Geometric Volume-Growth & Core-Plus-Tail Shell Decomposition -/

private lemma core_ball_growth (d : ℕ) {v t_r : ℝ} (hv : 0 ≤ v) (ht_r : 0 ≤ t_r) :
    (2 + v * t_r) ^ d ≤ (2 : ℝ) ^ d * (1 + v * t_r) ^ d := by
  have hvt : 0 ≤ v * t_r := mul_nonneg hv ht_r
  have hbase : 2 + v * t_r ≤ 2 * (1 + v * t_r) := by linarith
  calc
    (2 + v * t_r) ^ d ≤ (2 * (1 + v * t_r)) ^ d := pow_le_pow_left₀ (by linarith) hbase d
    _ = (2 : ℝ) ^ d * (1 + v * t_r) ^ d := mul_pow 2 (1 + v * t_r) d

private lemma tail_shell_growth (d : ℕ) {v t_r : ℝ} (hv : 0 ≤ v) (ht_r : 0 ≤ t_r) (k : ℕ) :
    (2 + v * t_r + (k + 1 : ℝ)) ^ d ≤
      (2 : ℝ) ^ d * (1 + v * t_r) ^ d * (1 + (k + 1 : ℝ)) ^ d := by
  have hvt : 0 ≤ v * t_r := mul_nonneg hv ht_r
  have hk : (0 : ℝ) ≤ (k + 1 : ℝ) := by positivity
  have hbase : 2 + v * t_r + (k + 1 : ℝ) ≤ 2 * (1 + v * t_r) * (1 + (k + 1 : ℝ)) := by
    nlinarith
  calc
    (2 + v * t_r + (k + 1 : ℝ)) ^ d
        ≤ (2 * (1 + v * t_r) * (1 + (k + 1 : ℝ))) ^ d :=
          pow_le_pow_left₀ (by linarith) hbase d
    _ = (2 * (1 + v * t_r)) ^ d * (1 + (k + 1 : ℝ)) ^ d :=
          mul_pow (2 * (1 + v * t_r)) (1 + (k + 1 : ℝ)) d
    _ = (2 : ℝ) ^ d * (1 + v * t_r) ^ d * (1 + (k + 1 : ℝ)) ^ d := by
          rw [mul_pow]

private lemma part2_geometricShellDecomposition : GeometricShellDecomposition := by
  intro d cardA κ C_LR μ v Jdot opNorm t_r delta hκ _hCLR _hμ hv hJdot hcardA hopNorm ht_r hdelta
  refine ⟨core_ball_growth d hv ht_r, tail_shell_growth d hv ht_r, ?_⟩
  have hcardA_real : (1 : ℝ) ≤ (cardA : ℝ) := by exact_mod_cast hcardA
  have hAsq : (cardA : ℝ) ≤ (cardA : ℝ) ^ 2 := by nlinarith
  have hvt : 0 ≤ v * t_r := mul_nonneg hv ht_r
  have hpow : 0 ≤ (1 + v * t_r) ^ d := pow_nonneg (by linarith) d
  have hcoeff_nonneg :
      0 ≤ κ * (2 : ℝ) ^ d * Jdot * delta * (1 + v * t_r) ^ d * opNorm := by
    positivity
  have hcore_le :
      κ * (2 : ℝ) ^ d * (cardA : ℝ) * Jdot * delta * (1 + v * t_r) ^ d * opNorm ≤
        κ * (2 : ℝ) ^ d * (cardA : ℝ) ^ 2 * Jdot * delta * (1 + v * t_r) ^ d * opNorm := by
    have hmul := mul_le_mul_of_nonneg_right hAsq hcoeff_nonneg
    calc
      κ * (2 : ℝ) ^ d * (cardA : ℝ) * Jdot * delta * (1 + v * t_r) ^ d * opNorm
          = (cardA : ℝ) * (κ * (2 : ℝ) ^ d * Jdot * delta * (1 + v * t_r) ^ d * opNorm) := by
            ring
      _ ≤ (cardA : ℝ) ^ 2 * (κ * (2 : ℝ) ^ d * Jdot * delta * (1 + v * t_r) ^ d * opNorm) := hmul
      _ = κ * (2 : ℝ) ^ d * (cardA : ℝ) ^ 2 * Jdot * delta * (1 + v * t_r) ^ d * opNorm := by
            ring
  have hrhs :
      2 * C_fr d κ C_LR μ * (cardA : ℝ) ^ 2 * Jdot * delta * (1 + v * t_r) ^ d * opNorm =
        κ * (2 : ℝ) ^ d * (cardA : ℝ) ^ 2 * Jdot * delta * (1 + v * t_r) ^ d * opNorm +
          κ * (2 : ℝ) ^ d * C_LR * (∑' k : ℕ, shellTerm d μ k) *
            (cardA : ℝ) ^ 2 * Jdot * delta * (1 + v * t_r) ^ d * opNorm := by
    unfold C_fr
    ring
  rw [hrhs]
  exact add_le_add_right hcore_le _

/-! ### Part 3: Driven-to-Frozen Time-Integral Bound (Lemma `lem:local-freezing`(a)) -/

private lemma driven_time_integral_le (d : ℕ) {v T u s : ℝ}
    (hv : 0 ≤ v) (hT : 0 < T) (hus : u ≤ s) :
    let τ : ℝ := T * (s - u)
    2 * T * (∫ r in u..s, (r - u) * (1 + v * (T * (s - r))) ^ d) ≤
      τ ^ 2 * (1 + v * τ) ^ d / T := by
  intro τ
  have hf_cont : Continuous (fun r : ℝ ↦ (r - u) * (1 + v * (T * (s - r))) ^ d) :=
    (continuous_id.sub continuous_const).mul
      ((continuous_const.add
        (continuous_const.mul (continuous_const.mul (continuous_const.sub continuous_id)))).pow d)
  have hf_int :
      IntervalIntegrable (fun r : ℝ ↦ (r - u) * (1 + v * (T * (s - r))) ^ d) volume u s :=
    hf_cont.intervalIntegrable u s
  have hg_cont : Continuous (fun r : ℝ ↦ (r - u) * (1 + v * τ) ^ d) :=
    (continuous_id.sub continuous_const).mul continuous_const
  have hg_int :
      IntervalIntegrable (fun r : ℝ ↦ (r - u) * (1 + v * τ) ^ d) volume u s :=
    hg_cont.intervalIntegrable u s
  have hint_mono :
      (∫ r in u..s, (r - u) * (1 + v * (T * (s - r))) ^ d) ≤
        ∫ r in u..s, (r - u) * (1 + v * τ) ^ d := by
    refine intervalIntegral.integral_mono_on hus hf_int hg_int fun r hr ↦ ?_
    have hru : 0 ≤ r - u := sub_nonneg.mpr hr.1
    have hsr : 0 ≤ s - r := sub_nonneg.mpr hr.2
    have hsr_le : s - r ≤ s - u := sub_le_sub_left hr.1 s
    have hTsr_nonneg : 0 ≤ T * (s - r) := mul_nonneg hT.le hsr
    have hTsr_le : T * (s - r) ≤ τ := mul_le_mul_of_nonneg_left hsr_le hT.le
    have hvTsr_nonneg : 0 ≤ v * (T * (s - r)) := mul_nonneg hv hTsr_nonneg
    have hbase : 1 + v * (T * (s - r)) ≤ 1 + v * τ :=
      add_le_add_left (mul_le_mul_of_nonneg_left hTsr_le hv) 1
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hbase d) hru
  have hint_eval :
      (∫ r in u..s, (r - u) * (1 + v * τ) ^ d) = (s - u) ^ 2 / 2 * (1 + v * τ) ^ d := by
    rw [intervalIntegral.integral_mul_const]
    congr 1
    rw [intervalIntegral.integral_comp_sub_right (fun x : ℝ ↦ x) u, sub_self, _root_.integral_id]
    ring
  have h2T : 0 ≤ 2 * T := by linarith
  have hTne : T ≠ 0 := hT.ne'
  calc
    2 * T * (∫ r in u..s, (r - u) * (1 + v * (T * (s - r))) ^ d)
        ≤ 2 * T * (∫ r in u..s, (r - u) * (1 + v * τ) ^ d) :=
          mul_le_mul_of_nonneg_left hint_mono h2T
    _ = 2 * T * ((s - u) ^ 2 / 2 * (1 + v * τ) ^ d) := by rw [hint_eval]
    _ = τ ^ 2 * (1 + v * τ) ^ d / T := by
          dsimp only [τ]
          field_simp [hTne]
          ring

private lemma part3_drivenToFrozenBound : DrivenToFrozenBound := by
  intro d cardA κ C_LR μ v Jdot opNorm T u s err_a hκ hCLR hμ hv hJdot _hcardA hopNorm hT _hu hus _hs τ
  have hmain :
      2 * T * (∫ r in u..s, (r - u) * (1 + v * (T * (s - r))) ^ d) ≤
        τ ^ 2 * (1 + v * τ) ^ d / T :=
    driven_time_integral_le d hv hT hus
  refine ⟨hmain, fun herr_a ↦ ?_⟩
  have hCfr : 0 < C_fr d κ C_LR μ := C_fr_pos d hκ hCLR hμ
  have hpref_nonneg : 0 ≤ C_fr d κ C_LR μ * (cardA : ℝ) ^ 2 * Jdot * opNorm := by positivity
  have hintegrand_eq :
      (fun r : ℝ ↦
        2 * C_fr d κ C_LR μ * (cardA : ℝ) ^ 2 * Jdot * (r - u) *
          (1 + v * (T * (s - r))) ^ d * opNorm) =
      (fun r : ℝ ↦
        (C_fr d κ C_LR μ * (cardA : ℝ) ^ 2 * Jdot * opNorm * 2) *
          ((r - u) * (1 + v * (T * (s - r))) ^ d)) := by
    funext r
    ring
  calc
    err_a ≤ T * (∫ r in u..s,
        2 * C_fr d κ C_LR μ * (cardA : ℝ) ^ 2 * Jdot * (r - u) *
          (1 + v * (T * (s - r))) ^ d * opNorm) := herr_a
    _ = T * ((C_fr d κ C_LR μ * (cardA : ℝ) ^ 2 * Jdot * opNorm * 2) *
          (∫ r in u..s, (r - u) * (1 + v * (T * (s - r))) ^ d)) := by
        rw [hintegrand_eq, intervalIntegral.integral_const_mul]
    _ = (C_fr d κ C_LR μ * (cardA : ℝ) ^ 2 * Jdot * opNorm) *
          (2 * T * (∫ r in u..s, (r - u) * (1 + v * (T * (s - r))) ^ d)) := by ring
    _ ≤ (C_fr d κ C_LR μ * (cardA : ℝ) ^ 2 * Jdot * opNorm) *
          (τ ^ 2 * (1 + v * τ) ^ d / T) :=
        mul_le_mul_of_nonneg_left hmain hpref_nonneg

/-! ### Part 4: Frozen-to-Frozen Time-Integral Bound (Lemma `lem:local-freezing`(b)) -/

private lemma frozen_time_integral_le (d : ℕ) {v τ : ℝ} (hv : 0 ≤ v) (hτ : 0 ≤ τ) :
    (∫ t in (0 : ℝ)..τ, (1 + v * (τ - t)) ^ d) ≤ τ * (1 + v * τ) ^ d := by
  have hf_cont : Continuous (fun t : ℝ ↦ (1 + v * (τ - t)) ^ d) :=
    (continuous_const.add (continuous_const.mul (continuous_const.sub continuous_id))).pow d
  have hf_int : IntervalIntegrable (fun t : ℝ ↦ (1 + v * (τ - t)) ^ d) volume 0 τ :=
    hf_cont.intervalIntegrable 0 τ
  have hg_int : IntervalIntegrable (fun _ : ℝ ↦ (1 + v * τ) ^ d) volume 0 τ :=
    continuous_const.intervalIntegrable 0 τ
  have hint_mono :
      (∫ t in (0 : ℝ)..τ, (1 + v * (τ - t)) ^ d) ≤ ∫ _ in (0 : ℝ)..τ, (1 + v * τ) ^ d := by
    refine intervalIntegral.integral_mono_on hτ hf_int hg_int fun t ht ↦ ?_
    have hτt_nonneg : 0 ≤ τ - t := sub_nonneg.mpr ht.2
    have hτt_le : τ - t ≤ τ := sub_le_self τ ht.1
    have hv_nonneg : 0 ≤ v * (τ - t) := mul_nonneg hv hτt_nonneg
    have hbase : 1 + v * (τ - t) ≤ 1 + v * τ :=
      add_le_add_left (mul_le_mul_of_nonneg_left hτt_le hv) 1
    exact pow_le_pow_left₀ (by linarith) hbase d
  have hconst : (∫ _ in (0 : ℝ)..τ, (1 + v * τ) ^ d) = τ * (1 + v * τ) ^ d := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  exact hint_mono.trans_eq hconst

private lemma part4_frozenToFrozenBound : FrozenToFrozenBound := by
  intro d cardA κ C_LR μ v Jdot opNorm u s τ err_b hκ hCLR hμ hv hJdot _hcardA hopNorm _hu _hs hτ
  have hmain :
      (∫ t in (0 : ℝ)..τ, (1 + v * (τ - t)) ^ d) ≤ τ * (1 + v * τ) ^ d :=
    frozen_time_integral_le d hv hτ
  refine ⟨hmain, fun herr_b ↦ ?_⟩
  have hCfr : 0 < C_fr d κ C_LR μ := C_fr_pos d hκ hCLR hμ
  have hpref_nonneg :
      0 ≤ 2 * C_fr d κ C_LR μ * (cardA : ℝ) ^ 2 * Jdot * opNorm * |s - u| := by
    positivity
  have hintegrand_eq :
      (fun t : ℝ ↦
        2 * C_fr d κ C_LR μ * (cardA : ℝ) ^ 2 * Jdot * |s - u| *
          (1 + v * (τ - t)) ^ d * opNorm) =
      (fun t : ℝ ↦
        (2 * C_fr d κ C_LR μ * (cardA : ℝ) ^ 2 * Jdot * opNorm * |s - u|) *
          (1 + v * (τ - t)) ^ d) := by
    funext t
    ring
  calc
    err_b ≤ ∫ t in (0 : ℝ)..τ,
        2 * C_fr d κ C_LR μ * (cardA : ℝ) ^ 2 * Jdot * |s - u| *
          (1 + v * (τ - t)) ^ d * opNorm := herr_b
    _ = (2 * C_fr d κ C_LR μ * (cardA : ℝ) ^ 2 * Jdot * opNorm * |s - u|) *
          (∫ t in (0 : ℝ)..τ, (1 + v * (τ - t)) ^ d) := by
        rw [hintegrand_eq, intervalIntegral.integral_const_mul]
    _ ≤ (2 * C_fr d κ C_LR μ * (cardA : ℝ) ^ 2 * Jdot * opNorm * |s - u|) *
          (τ * (1 + v * τ) ^ d) :=
        mul_le_mul_of_nonneg_left hmain hpref_nonneg
    _ = 2 * C_fr d κ C_LR μ * (cardA : ℝ) ^ 2 * Jdot * opNorm *
          |s - u| * τ * (1 + v * τ) ^ d := by ring

/-! ### Main Target Theorem & Mandatory Non-Vacuity Witness -/

/-- Full certified proof of the locked specification `TargetProp` for Lemma `lem:local-freezing`. -/
theorem target_theorem : TargetProp :=
  ⟨part1_shellSeriesProperties,
   part2_geometricShellDecomposition,
   part3_drivenToFrozenBound,
   part4_frozenToFrozenBound⟩

/-- Mandatory non-vacuity witness proving `WitnessProp` on a concrete 2D lattice instance. -/
theorem hypotheses_satisfiable : WitnessProp := by
  have hsum : Summable (shellTerm 2 1) := summable_shellTerm 2 (by norm_num)
  have hCfr : 0 < C_fr 2 1 1 1 := C_fr_pos 2 (by norm_num) (by norm_num) (by norm_num)
  let fa : ℝ → ℝ := fun r ↦
    2 * C_fr 2 1 1 1 * ((2 : ℕ) : ℝ) ^ 2 * 1 * (r - 0) *
      (1 + 1 * (4 * (1 / 2 - r))) ^ (2 : ℕ) * 1
  have hfa_cont : Continuous fa := by
    dsimp only [fa]
    exact ((continuous_const.mul (continuous_id.sub continuous_const)).mul
      ((continuous_const.add
        (continuous_const.mul
          (continuous_const.mul (continuous_const.sub continuous_id)))).pow 2)).mul
      continuous_const
  have hA_pos : 0 < 2 * C_fr 2 1 1 1 * ((2 : ℕ) : ℝ) ^ 2 * 1 := by
    have h2 : (0 : ℝ) < ((2 : ℕ) : ℝ) ^ 2 := by norm_num
    exact mul_pos (mul_pos (mul_pos (by norm_num) hCfr) h2) zero_lt_one
  have hfa_nonneg : ∀ r ∈ Set.Ioc (0 : ℝ) (1 / 2), 0 ≤ fa r := by
    intro r hr
    dsimp only [fa]
    have hr0 : 0 ≤ r - 0 := by linarith [hr.1]
    exact mul_nonneg (mul_nonneg (mul_nonneg hA_pos.le hr0) (sq_nonneg _)) zero_le_one
  have hfa_pos_pt : ∃ c ∈ Set.Icc (0 : ℝ) (1 / 2), 0 < fa c := by
    refine ⟨1 / 4, ⟨by norm_num, by norm_num⟩, ?_⟩
    dsimp only [fa]
    have hr_pos : (0 : ℝ) < (1 / 4 : ℝ) - 0 := by norm_num
    have hsq_pos : (0 : ℝ) < (1 + 1 * (4 * ((1 / 2 : ℝ) - 1 / 4))) ^ (2 : ℕ) := by norm_num
    exact mul_pos (mul_pos (mul_pos hA_pos hr_pos) hsq_pos) zero_lt_one
  have herr_a_pos : 0 < (4 : ℝ) * (∫ r in (0 : ℝ)..(1 / 2 : ℝ), fa r) :=
    mul_pos (by norm_num)
      (intervalIntegral.integral_pos (by norm_num) hfa_cont.continuousOn hfa_nonneg hfa_pos_pt)
  let fb : ℝ → ℝ := fun t ↦
    2 * C_fr 2 1 1 1 * ((2 : ℕ) : ℝ) ^ 2 * 1 * |(1 / 2 : ℝ) - 0| *
      (1 + 1 * (2 - t)) ^ (2 : ℕ) * 1
  have hfb_cont : Continuous fb := by
    dsimp only [fb]
    exact (continuous_const.mul
      ((continuous_const.add
        (continuous_const.mul (continuous_const.sub continuous_id))).pow 2)).mul
      continuous_const
  have hB_pos : 0 < 2 * C_fr 2 1 1 1 * ((2 : ℕ) : ℝ) ^ 2 * 1 * |(1 / 2 : ℝ) - 0| :=
    mul_pos hA_pos (by norm_num)
  have hfb_nonneg : ∀ t ∈ Set.Ioc (0 : ℝ) 2, 0 ≤ fb t := by
    intro t _
    dsimp only [fb]
    exact mul_nonneg (mul_nonneg hB_pos.le (sq_nonneg _)) zero_le_one
  have hfb_pos_pt : ∃ c ∈ Set.Icc (0 : ℝ) 2, 0 < fb c := by
    refine ⟨1, ⟨by norm_num, by norm_num⟩, ?_⟩
    dsimp only [fb]
    have hsq_pos : (0 : ℝ) < (1 + 1 * (2 - (1 : ℝ))) ^ (2 : ℕ) := by norm_num
    exact mul_pos (mul_pos hB_pos hsq_pos) zero_lt_one
  have herr_b_pos : 0 < ∫ t in (0 : ℝ)..(2 : ℝ), fb t :=
    intervalIntegral.integral_pos (by norm_num) hfb_cont.continuousOn hfb_nonneg hfb_pos_pt
  refine ⟨2, 2, 1, 1, 1, 1, 1, 1, 4, 0, 1 / 2, 2, 1, 1,
    (4 : ℝ) * (∫ r in (0 : ℝ)..(1 / 2 : ℝ), fa r),
    (∫ t in (0 : ℝ)..(2 : ℝ), fb t), ?_⟩
  exact ⟨
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    by norm_num, rfl, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    by norm_num, by norm_num, hsum, hCfr, herr_a_pos, le_rfl, herr_b_pos, le_rfl
  ⟩

end QIMP.LocalFreezing
