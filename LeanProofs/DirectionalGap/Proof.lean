import LeanProofs.DirectionalGap.Spec
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.Algebra.BigOperators.Fin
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
# Formal Proof: Section `sec:directional-gap` (Directional Gap `Δ_V` on Minimal Common Invariant Subspace `V`)

Proves `QIMP.DirectionalGap.target_theorem : TargetProp` and
`QIMP.DirectionalGap.hypotheses_satisfiable : WitnessProp` against the locked specification in
`cases/2026_04_directional_gap/Spec.lean`.
-/

namespace QIMP.DirectionalGap

open scoped Matrix
open intervalIntegral

/-! ### Part A: Minimal Invariant Subspace, Finite-Dimensional Drazin Invariance, and Gap Monotonicity -/

private lemma mem_tracelessSubmodule_iff {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) :
    X ∈ tracelessSubmodule d ↔ X.trace = 0 := by
  simp only [tracelessSubmodule, LinearMap.mem_ker, Matrix.traceLinearMap_apply]

/-- Part A (i): The lattice infimum `minimalInvariantSubspace L drho` is a traceless
common `L`-invariant subspace containing `drho s` for all `s ∈ [0, 1]`, and is contained
in every common `L`-invariant subspace containing `drho`. -/
private lemma partA1_minimal_invariant : PartA1MinimalInvariant := by
  intro d L drho hdrho_tr hL_tr
  let S : Set (Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) :=
    {W | W ≤ tracelessSubmodule d ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, drho s ∈ W) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ X ∈ W, L s X ∈ W)}
  have hT_mem : tracelessSubmodule d ∈ S :=
    ⟨le_rfl, fun s hs => (mem_tracelessSubmodule_iff _).mpr (hdrho_tr s hs), hL_tr⟩
  have hV_le_tr : minimalInvariantSubspace L drho ≤ tracelessSubmodule d :=
    sInf_le hT_mem
  have hV_drho : ∀ s ∈ Set.Icc (0 : ℝ) 1, drho s ∈ minimalInvariantSubspace L drho := by
    intro s hs
    rw [minimalInvariantSubspace, Submodule.mem_sInf]
    intro W hW
    exact hW.2.1 s hs
  have hV_inv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ∀ X ∈ minimalInvariantSubspace L drho, L s X ∈ minimalInvariantSubspace L drho := by
    intro s hs X hX
    rw [minimalInvariantSubspace, Submodule.mem_sInf] at hX ⊢
    intro W hW
    exact hW.2.2 s hs X (hX W hW)
  have hV_min : ∀ W : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ),
      (∀ s ∈ Set.Icc (0 : ℝ) 1, drho s ∈ W) →
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ X ∈ W, L s X ∈ W) →
      minimalInvariantSubspace L drho ≤ W := by
    intro W hW_drho hW_inv
    have hW'_mem : W ⊓ tracelessSubmodule d ∈ S := by
      refine ⟨inf_le_right, ?_, ?_⟩
      · intro s hs
        exact Submodule.mem_inf.mpr
          ⟨hW_drho s hs, (mem_tracelessSubmodule_iff _).mpr (hdrho_tr s hs)⟩
      · intro s hs X hX
        have hX' := Submodule.mem_inf.mp hX
        exact Submodule.mem_inf.mpr ⟨hW_inv s hs X hX'.1, hL_tr s hs X hX'.2⟩
    exact (sInf_le hW'_mem).trans inf_le_left
  exact ⟨hV_le_tr, hV_drho, hV_inv, hV_min⟩

/-- Part A (ii): Finite-dimensional bijectivity of `L s` on `V` and exact Drazin invariance
`L_s^# V = V`, yielding `L_s^# (drho s) ∈ V`. -/
private lemma partA2_drazin_invariance : PartA2DrazinInvariance := by
  intro d L drho s Lsharp hdrho_tr hL_tr hs hL_inj hinv _hLsharp_tr
  obtain ⟨hV_le_tr, hV_drho, hV_inv, _⟩ := partA1_minimal_invariant d L drho hdrho_tr hL_tr
  set V : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ) := minimalInvariantSubspace L drho
  have hL_inj_V : ∀ X ∈ V, L s X = 0 → X = 0 :=
    fun X hX h0 => hL_inj X (hV_le_tr hX) h0
  haveI : FiniteDimensional ℂ (Matrix (Fin d) (Fin d) ℂ) :=
    FiniteDimensional.of_fintype_basis (Matrix.stdBasis ℂ (Fin d) (Fin d))
  let f : V →ₗ[ℂ] V :=
    { toFun := fun x => ⟨L s x.1, hV_inv s hs x.1 x.2⟩
      map_add' := fun x y => Subtype.ext ((L s).map_add x.1 y.1)
      map_smul' := fun c x => Subtype.ext (by simp) }
  have hf_inj : Function.Injective f := by
    intro x y hxy
    have hsub : L s (x.1 - y.1) = 0 := by
      rw [(L s).map_sub, sub_eq_zero]
      exact congrArg Subtype.val hxy
    have hdiff : x.1 - y.1 = 0 := hL_inj_V (x.1 - y.1) (V.sub_mem x.2 y.2) hsub
    exact Subtype.ext (sub_eq_zero.mp hdiff)
  have hf_surj : Function.Surjective f := LinearMap.surjective_of_injective hf_inj
  have hL_surj_V : ∀ Y ∈ V, ∃ X ∈ V, L s X = Y := by
    intro Y hY
    obtain ⟨⟨X, hXV⟩, hXeq⟩ := hf_surj ⟨Y, hY⟩
    exact ⟨X, hXV, congrArg Subtype.val hXeq⟩
  have hLsharp_V : ∀ X ∈ V, Lsharp X ∈ V := by
    intro X hX
    obtain ⟨Z, hZV, hLZ⟩ := hL_surj_V X hX
    rw [← hLZ, (hinv Z (hV_le_tr hZV)).2]
    exact hZV
  have hLsharp_surj_V : ∀ Y ∈ V, ∃ X ∈ V, Lsharp X = Y := by
    intro Y hY
    exact ⟨L s Y, hV_inv s hs Y hY, (hinv Y (hV_le_tr hY)).2⟩
  have hLsharp_drho : Lsharp (drho s) ∈ V := hLsharp_V (drho s) (hV_drho s hs)
  exact ⟨hL_inj_V, hL_surj_V, hLsharp_V, hLsharp_surj_V, hLsharp_drho⟩

private lemma rayleighValues_nonempty_of_ne_bot {d : ℕ}
    {U : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)} (hU : U ≠ ⊥)
    (f : ℝ → Matrix (Fin d) (Fin d) ℂ → ℝ) :
    (rayleighValues U f).Nonempty := by
  obtain ⟨X, hXU, hXne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
  exact ⟨f 0 X, 0, ⟨le_rfl, zero_le_one⟩, X, hXU, hXne, rfl⟩

private lemma rayleighValues_mono {d : ℕ}
    {V W : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)} (hVW : V ≤ W)
    (f : ℝ → Matrix (Fin d) (Fin d) ℂ → ℝ) :
    rayleighValues V f ⊆ rayleighValues W f := by
  rintro r ⟨s, hs, X, hXV, hXne, rfl⟩
  exact ⟨s, hs, X, hVW hXV, hXne, rfl⟩

/-- Part A (iii): Pointwise and exact `sInf`/`sSup` monotonicity of directional spectral gaps
and moving-norm growth rates under `V ≤ W`. -/
private lemma partA3_gap_monotonicity : PartA3GapMonotonicity := by
  refine ⟨?_, ?_, ?_⟩
  · intro d V W rayleigh gapW hVW hbound X hXV hXne
    exact hbound X (hVW hXV) hXne
  · intro d V W rayleigh gapW hVW hVne hbound
    have hpt : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ X ∈ V, X ≠ 0 → gapW ≤ rayleigh s X :=
      fun s hs X hXV hXne => hbound s hs X (hVW hXV) hXne
    have hV_nonempty : (rayleighValues V rayleigh).Nonempty :=
      rayleighValues_nonempty_of_ne_bot hVne rayleigh
    have hW_bdd : BddBelow (rayleighValues W rayleigh) := by
      refine ⟨gapW, ?_⟩
      rintro r ⟨s, hs, X, hXW, hXne, rfl⟩
      exact hbound s hs X hXW hXne
    have hgap_le : gapW ≤ directionalGap V rayleigh := by
      apply le_csInf hV_nonempty
      rintro r ⟨s, hs, X, hXV, hXne, rfl⟩
      exact hpt s hs X hXV hXne
    have hmono : directionalGap W rayleigh ≤ directionalGap V rayleigh :=
      csInf_le_csInf hW_bdd hV_nonempty (rayleighValues_mono hVW rayleigh)
    exact ⟨hpt, hgap_le, hmono⟩
  · intro d V W growth hW hVW hVne hbound
    have hpt : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ X ∈ V, X ≠ 0 → growth s X ≤ hW :=
      fun s hs X hXV hXne => hbound s hs X (hVW hXV) hXne
    have hV_nonempty : (rayleighValues V growth).Nonempty :=
      rayleighValues_nonempty_of_ne_bot hVne growth
    have hW_bdd : BddAbove (rayleighValues W growth) := by
      refine ⟨hW, ?_⟩
      rintro r ⟨s, hs, X, hXW, hXne, rfl⟩
      exact hbound s hs X hXW hXne
    have hgrowth_le : directionalGrowth V growth ≤ hW := by
      apply csSup_le hV_nonempty
      rintro r ⟨s, hs, X, hXV, hXne, rfl⟩
      exact hpt s hs X hXV hXne
    have hmono : directionalGrowth V growth ≤ directionalGrowth W growth :=
      csSup_le_csSup hW_bdd hV_nonempty (rayleighValues_mono hVW growth)
    exact ⟨hpt, hgrowth_le, hmono⟩

/-! ### Part B: Restricted Directional-Gap Grönwall, `O(1/T^2)` Remainder, and Half-Gap Kernel -/

/-- Part B (i): Restricted differential Grönwall contraction via integrating factor and the
Lagrange mean value theorem. -/
private lemma partB1_gronwall : PartB1Gronwall := by
  intro T Δ_V h_V r s φ φ' _hT _hΔ _hgap _hr hrs _hs hcont _hnonneg hderiv hineq
  have h1 : φ s ≤ Real.exp (-2 * (T * Δ_V - h_V) * (s - r)) * φ r := by
    rcases hrs.eq_or_lt with rfl | hlt
    · simp
    · set c : ℝ := 2 * (T * Δ_V - h_V) with hc_def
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
      have hψr : ψ r = φ r := by simp [ψ]
      rw [hψr] at hψ_le
      have hmul_le := mul_le_mul_of_nonneg_left hψ_le (Real.exp_nonneg (-c * (s - r)))
      have hcancel : Real.exp (-c * (s - r)) * ψ s = φ s := by
        dsimp only [ψ]
        rw [← mul_assoc, ← Real.exp_add]
        have hzero : -c * (s - r) + c * (s - r) = 0 := by ring
        rw [hzero, Real.exp_zero, one_mul]
      rw [hcancel] at hmul_le
      have hexp_eq : -c * (s - r) = -2 * (T * Δ_V - h_V) * (s - r) := by
        rw [hc_def]; ring
      rwa [hexp_eq] at hmul_le
  refine ⟨h1, ?_⟩
  have hsq : Real.sqrt (φ s) ≤
      Real.sqrt (Real.exp (-2 * (T * Δ_V - h_V) * (s - r)) * φ r) :=
    Real.sqrt_le_sqrt h1
  have hexp_sq : Real.exp (-2 * (T * Δ_V - h_V) * (s - r)) =
      Real.exp (-(T * Δ_V - h_V) * (s - r)) *
        Real.exp (-(T * Δ_V - h_V) * (s - r)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp_sq, Real.sqrt_mul (mul_self_nonneg _) (φ r),
    Real.sqrt_mul_self (Real.exp_nonneg _)] at hsq
  exact hsq

/-- Exact evaluation of the exponential damping integral via FTC-2. -/
private lemma integral_exp_decay (D_V a s : ℝ) (ha : a ≠ 0) :
    ∫ r in (0 : ℝ)..s, D_V * Real.exp (-a * (s - r)) =
      D_V * ((1 - Real.exp (-a * s)) / a) := by
  let F : ℝ → ℝ := fun r => (D_V / a) * Real.exp (-a * (s - r))
  have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) s,
      HasDerivAt F (D_V * Real.exp (-a * (s - r))) r := by
    intro r _
    have h1 : HasDerivAt (fun x : ℝ => s - x) (-1) r :=
      (hasDerivAt_id r).const_sub s
    have h2 : HasDerivAt (fun x : ℝ => -a * (s - x)) a r := by
      convert h1.const_mul (-a) using 1
      ring
    have h3 : HasDerivAt (fun x : ℝ => Real.exp (-a * (s - x)))
        (Real.exp (-a * (s - r)) * a) r := h2.exp
    have h4 : HasDerivAt F ((D_V / a) * (Real.exp (-a * (s - r)) * a)) r :=
      h3.const_mul (D_V / a)
    convert h4 using 1
    field_simp [ha]
    ring
  have hint : IntervalIntegrable (fun r : ℝ => D_V * Real.exp (-a * (s - r)))
      MeasureTheory.volume 0 s := by
    have hcont : Continuous fun r : ℝ => D_V * Real.exp (-a * (s - r)) :=
      continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id)))
    exact hcont.intervalIntegrable 0 s
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  simp only [sub_self, mul_zero, Real.exp_zero, mul_one, sub_zero]
  ring

/-- Part B (ii): Exact integrated remainder bound and `2 * D_V / (T^2 * Δ_V)` threshold bound. -/
private lemma partB2_remainder : PartB2Remainder := by
  intro T Δ_V h_V D_V s rem hT hΔ hgap hD _hs hrem
  have ha_pos : 0 < T * Δ_V - h_V := sub_pos.mpr hgap
  have hint_eq :
      ∫ r in (0 : ℝ)..s, D_V * Real.exp (-(T * Δ_V - h_V) * (s - r)) =
        D_V * ((1 - Real.exp (-(T * Δ_V - h_V) * s)) / (T * Δ_V - h_V)) :=
    integral_exp_decay D_V (T * Δ_V - h_V) s ha_pos.ne'
  have h1 :
      rem ≤ (D_V / T) *
        ((1 - Real.exp (-(T * Δ_V - h_V) * s)) / (T * Δ_V - h_V)) := by
    rw [hint_eq] at hrem
    calc
      rem ≤ (1 / T) *
            (D_V * ((1 - Real.exp (-(T * Δ_V - h_V) * s)) / (T * Δ_V - h_V))) :=
          hrem
      _ = (D_V / T) *
            ((1 - Real.exp (-(T * Δ_V - h_V) * s)) / (T * Δ_V - h_V)) := by
          ring
  refine ⟨h1, ?_⟩
  intro hthresh
  have hhalf : T * Δ_V / 2 ≤ T * Δ_V - h_V := by
    have hmax : h_V ≤ max h_V 0 := le_max_left h_V 0
    linarith
  have hhalf_pos : 0 < T * Δ_V / 2 := by positivity
  have hnum_le : 1 - Real.exp (-(T * Δ_V - h_V) * s) ≤ 1 := by
    linarith [Real.exp_pos (-(T * Δ_V - h_V) * s)]
  have hfrac_le :
      (1 - Real.exp (-(T * Δ_V - h_V) * s)) / (T * Δ_V - h_V) ≤
        2 / (T * Δ_V) := by
    calc
      (1 - Real.exp (-(T * Δ_V - h_V) * s)) / (T * Δ_V - h_V)
          ≤ 1 / (T * Δ_V - h_V) :=
          (div_le_div_iff_of_pos_right ha_pos).mpr hnum_le
      _ ≤ 1 / (T * Δ_V / 2) :=
          one_div_le_one_div_of_le hhalf_pos hhalf
      _ = 2 / (T * Δ_V) := by
          field_simp [hT.ne', hΔ.ne']
  calc
    rem ≤ (D_V / T) *
          ((1 - Real.exp (-(T * Δ_V - h_V) * s)) / (T * Δ_V - h_V)) := h1
    _ ≤ (D_V / T) * (2 / (T * Δ_V)) :=
        mul_le_mul_of_nonneg_left hfrac_le (div_nonneg hD hT.le)
    _ = (2 * D_V) / (T ^ 2 * Δ_V) := by
        field_simp [hT.ne', hΔ.ne']
        ring

/-- Part B (iii): Half-gap driven-relaxation kernel comparison under `2 * max h_V 0 ≤ T * Δ_V`. -/
private lemma partB3_driven_kernel : PartB3DrivenKernel := by
  intro T Δ_V h_V D_V r s _hT _hΔ hthresh hD _hr hrs _hs
  have hexp_arg : -(T * Δ_V - h_V) * (s - r) ≤ -Δ_V * T * (s - r) / 2 := by
    have hmax : h_V ≤ max h_V 0 := le_max_left h_V 0
    have hrate : -(T * Δ_V - h_V) ≤ -(T * Δ_V / 2) := by linarith
    calc
      -(T * Δ_V - h_V) * (s - r) ≤ -(T * Δ_V / 2) * (s - r) :=
        mul_le_mul_of_nonneg_right hrate (sub_nonneg.mpr hrs)
      _ = -Δ_V * T * (s - r) / 2 := by ring
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg) hD

/-- Main theorem combining Parts A and B of Section `sec:directional-gap`. -/
theorem target_theorem : TargetProp :=
  ⟨partA1_minimal_invariant,
   partA2_drazin_invariance,
   partA3_gap_monotonicity,
   partB1_gronwall,
   partB2_remainder,
   partB3_driven_kernel⟩

/-! ### Mandatory Non-Vacuity Witness on `Fin 2` -/

private lemma matrix_fin2_ext {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j
  rcases i with ⟨_ | _ | n, hn⟩
  · rcases j with ⟨_ | _ | m, hm⟩
    · exact h00
    · exact h01
    · omega
  · rcases j with ⟨_ | _ | m, hm⟩
    · exact h10
    · exact h11
    · omega
  · omega

private lemma pauliZ_00 : pauliZ 0 0 = 1 := rfl
private lemma pauliZ_01 : pauliZ 0 1 = 0 := rfl
private lemma pauliZ_10 : pauliZ 1 0 = 0 := rfl
private lemma pauliZ_11 : pauliZ 1 1 = -1 := rfl

private lemma ket0Bra1_00 : ket0Bra1 0 0 = 0 := rfl
private lemma ket0Bra1_01 : ket0Bra1 0 1 = 1 := rfl
private lemma ket0Bra1_10 : ket0Bra1 1 0 = 0 := rfl
private lemma ket0Bra1_11 : ket0Bra1 1 1 = 0 := rfl

private lemma ket1Bra0_00 : ket1Bra0 0 0 = 0 := rfl
private lemma ket1Bra0_01 : ket1Bra0 0 1 = 0 := rfl
private lemma ket1Bra0_10 : ket1Bra0 1 0 = 1 := rfl
private lemma ket1Bra0_11 : ket1Bra0 1 1 = 0 := rfl

/-- Time-dependent trace-annihilating diagonal qubit generator with steady state
`ρ(u) = (I + u σ_z) / 2`, relaxation rate `1` on `span {σ_z}`, and slow rate `1/100`
on off-diagonal coherences `|0⟩⟨1|`, `|1⟩⟨0|`. -/
private noncomputable def witnessL (u : ℝ) : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun X :=
    !![((u : ℂ) * (X 0 0 + X 1 1) - (X 0 0 - X 1 1)) / 2, -(1 / 100 : ℂ) * X 0 1;
       -(1 / 100 : ℂ) * X 1 0, -(((u : ℂ) * (X 0 0 + X 1 1) - (X 0 0 - X 1 1)) / 2)]
  map_add' X Y := by
    apply matrix_fin2_ext <;>
      simp only [Matrix.add_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] <;> ring
  map_smul' c X := by
    apply matrix_fin2_ext <;>
      simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] <;> ring

private lemma witnessL_00 (u : ℝ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    witnessL u X 0 0 = ((u : ℂ) * (X 0 0 + X 1 1) - (X 0 0 - X 1 1)) / 2 := rfl
private lemma witnessL_01 (u : ℝ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    witnessL u X 0 1 = -(1 / 100 : ℂ) * X 0 1 := rfl
private lemma witnessL_10 (u : ℝ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    witnessL u X 1 0 = -(1 / 100 : ℂ) * X 1 0 := rfl
private lemma witnessL_11 (u : ℝ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    witnessL u X 1 1 = -(((u : ℂ) * (X 0 0 + X 1 1) - (X 0 0 - X 1 1)) / 2) := rfl

/-- Exact Drazin inverse of `witnessL u` on `tracelessSubmodule 2`. -/
private noncomputable def witnessLsharp : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun X :=
    !![-(X 0 0 - X 1 1) / 2, (-100 : ℂ) * X 0 1;
       (-100 : ℂ) * X 1 0, (X 0 0 - X 1 1) / 2]
  map_add' X Y := by
    apply matrix_fin2_ext <;>
      simp only [Matrix.add_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] <;> ring
  map_smul' c X := by
    apply matrix_fin2_ext <;>
      simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] <;> ring

private lemma witnessLsharp_00 (X : Matrix (Fin 2) (Fin 2) ℂ) :
    witnessLsharp X 0 0 = -(X 0 0 - X 1 1) / 2 := rfl
private lemma witnessLsharp_01 (X : Matrix (Fin 2) (Fin 2) ℂ) :
    witnessLsharp X 0 1 = (-100 : ℂ) * X 0 1 := rfl
private lemma witnessLsharp_10 (X : Matrix (Fin 2) (Fin 2) ℂ) :
    witnessLsharp X 1 0 = (-100 : ℂ) * X 1 0 := rfl
private lemma witnessLsharp_11 (X : Matrix (Fin 2) (Fin 2) ℂ) :
    witnessLsharp X 1 1 = (X 0 0 - X 1 1) / 2 := rfl

private lemma trace_fin2 (A : Matrix (Fin 2) (Fin 2) ℂ) :
    A.trace = A 0 0 + A 1 1 := by
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]

private lemma conjTranspose_mul_trace_fin2 (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    (Aᴴ * B).trace =
      star (A 0 0) * B 0 0 + star (A 1 0) * B 1 0 +
      (star (A 0 1) * B 0 1 + star (A 1 1) * B 1 1) := by
  rw [trace_fin2]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]

private lemma re_star_mul_self (z : ℂ) : (star z * z).re = Complex.normSq z := by
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.normSq_apply]
  ring

private lemma re_star_mul_neg (z : ℂ) : (star z * (-z)).re = -Complex.normSq z := by
  rw [mul_neg, Complex.neg_re, re_star_mul_self]

private lemma re_star_mul_ofReal_mul (r : ℝ) (z : ℂ) :
    (star z * ((r : ℂ) * z)).re = r * Complex.normSq z := by
  have h : star z * ((r : ℂ) * z) = (r : ℂ) * (star z * z) := by ring
  rw [h, Complex.re_ofReal_mul, re_star_mul_self]

private lemma re_star_mul_neg_div_hundred (z : ℂ) :
    (star z * (-(1 / 100 : ℂ) * z)).re = -(1 / 100 : ℝ) * Complex.normSq z := by
  have hcast : (-(1 / 100 : ℂ)) = ((-(1 / 100 : ℝ) : ℝ) : ℂ) := by
    simp only [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  rw [hcast, re_star_mul_ofReal_mul]

private lemma hsRayleigh_den_eq (X : Matrix (Fin 2) (Fin 2) ℂ) :
    ((Xᴴ * X).trace).re =
      Complex.normSq (X 0 0) + Complex.normSq (X 1 0) +
      (Complex.normSq (X 0 1) + Complex.normSq (X 1 1)) := by
  rw [conjTranspose_mul_trace_fin2]
  simp only [Complex.add_re, re_star_mul_self]

private lemma hsRayleigh_den_pos {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : X ≠ 0) :
    0 < ((Xᴴ * X).trace).re := by
  rw [hsRayleigh_den_eq]
  have h00 := Complex.normSq_nonneg (X 0 0)
  have h01 := Complex.normSq_nonneg (X 0 1)
  have h10 := Complex.normSq_nonneg (X 1 0)
  have h11 := Complex.normSq_nonneg (X 1 1)
  refine lt_of_le_of_ne (by linarith) ?_
  intro hzero
  have hz00 : X 0 0 = 0 := Complex.normSq_eq_zero.mp (by linarith)
  have hz01 : X 0 1 = 0 := Complex.normSq_eq_zero.mp (by linarith)
  have hz10 : X 1 0 = 0 := Complex.normSq_eq_zero.mp (by linarith)
  have hz11 : X 1 1 = 0 := Complex.normSq_eq_zero.mp (by linarith)
  exact hX (matrix_fin2_ext hz00 hz01 hz10 hz11)

private lemma hsRayleigh_num_eq (u : ℝ) {X : Matrix (Fin 2) (Fin 2) ℂ}
    (hX : X ∈ tracelessSubmodule 2) :
    -((Xᴴ * witnessL u X).trace).re =
      Complex.normSq (X 0 0) + (1 / 100 : ℝ) * Complex.normSq (X 1 0) +
      ((1 / 100 : ℝ) * Complex.normSq (X 0 1) + Complex.normSq (X 1 1)) := by
  have htr : X 0 0 + X 1 1 = 0 := by
    rw [← trace_fin2]
    exact (mem_tracelessSubmodule_iff X).mp hX
  have h11 : X 1 1 = -X 0 0 := by
    calc
      X 1 1 = -X 0 0 + (X 0 0 + X 1 1) := by ring
      _ = -X 0 0 := by rw [htr, add_zero]
  have hL00 : witnessL u X 0 0 = -X 0 0 := by
    rw [witnessL_00, h11]
    ring
  have hL11 : witnessL u X 1 1 = -X 1 1 := by
    rw [witnessL_11, h11]
    ring
  rw [conjTranspose_mul_trace_fin2, hL00, hL11, witnessL_01, witnessL_10]
  simp only [Complex.add_re, re_star_mul_neg, re_star_mul_neg_div_hundred]
  ring

/-- Non-vacuity witness on `Fin 2` demonstrating the 100× separation `λ_global = 1/100 ≪ Δ_V = 1`
on `V = span {σ_z} < tracelessSubmodule 2`, exact Drazin inverse `Lsharp`, and an intermediate
adiabatic regime (`T = 2, h_V = 1`) where the global threshold fails (`T * λ_global < h_V`) while
the directional threshold succeeds (`2 * max h_V 0 ≤ T * Δ_V`). -/
theorem hypotheses_satisfiable : WitnessProp := by
  let L : ℝ → (Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) := witnessL
  let drho : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun _ => pauliZ
  let Lsharp : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ := witnessLsharp
  let W : Submodule ℂ (Matrix (Fin 2) (Fin 2) ℂ) :=
    Submodule.span ℂ ({pauliZ} : Set (Matrix (Fin 2) (Fin 2) ℂ))
  let growth : ℝ → Matrix (Fin 2) (Fin 2) ℂ → ℝ := fun u X => (2 : ℝ) - hsRayleigh L u X
  let T : ℝ := 2
  let lam_global : ℝ := 1 / 100
  let Δ_V : ℝ := 1
  let h_V : ℝ := 1
  let h_global : ℝ := 199 / 100
  let D_V : ℝ := 1
  let r : ℝ := 0
  let s : ℝ := 1
  let φ : ℝ → ℝ := fun u => Real.exp (-2 * (T * Δ_V - h_V) * (u - r))
  let φ' : ℝ → ℝ :=
    fun u => -2 * (T * Δ_V - h_V) * Real.exp (-2 * (T * Δ_V - h_V) * (u - r))
  let rem : ℝ :=
    (1 / T) * ∫ u in (0 : ℝ)..s, D_V * Real.exp (-(T * Δ_V - h_V) * (s - u))
  have hpauliZ_tr : pauliZ ∈ tracelessSubmodule 2 := by
    rw [mem_tracelessSubmodule_iff, trace_fin2, pauliZ_00, pauliZ_11]
    norm_num
  have hpauliZ_ne : pauliZ ≠ 0 := by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
    simp only [pauliZ_00, Matrix.zero_apply] at h00
    exact one_ne_zero h00
  have hket01_tr : ket0Bra1 ∈ tracelessSubmodule 2 := by
    rw [mem_tracelessSubmodule_iff, trace_fin2, ket0Bra1_00, ket0Bra1_11]
    norm_num
  have hket01_ne : ket0Bra1 ≠ 0 := by
    intro h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
    simp only [ket0Bra1_01, Matrix.zero_apply] at h01
    exact one_ne_zero h01
  have hket10_tr : ket1Bra0 ∈ tracelessSubmodule 2 := by
    rw [mem_tracelessSubmodule_iff, trace_fin2, ket1Bra0_00, ket1Bra0_11]
    norm_num
  have hket01_not_W : ket0Bra1 ∉ W := by
    intro h
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) hc
    simp only [Matrix.smul_apply, smul_eq_mul, pauliZ_01, ket0Bra1_01, mul_zero] at h01
    exact zero_ne_one h01
  have hket10_not_W : ket1Bra0 ∉ W := by
    intro h
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h
    have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 0) hc
    simp only [Matrix.smul_apply, smul_eq_mul, pauliZ_10, ket1Bra0_10, mul_zero] at h10
    exact zero_ne_one h10
  have hW_le_tr : W ≤ tracelessSubmodule 2 :=
    (Submodule.span_singleton_le_iff_mem pauliZ (tracelessSubmodule 2)).mpr hpauliZ_tr
  have hW_lt_tr : W < tracelessSubmodule 2 :=
    lt_of_le_of_ne hW_le_tr (fun hEq => hket01_not_W (hEq ▸ hket01_tr))
  have hL_ne : L 0 ≠ L 1 := by
    intro h
    let I₂ : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), 0; 0, 1]
    have h00 := congrArg
      (fun f : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ => f I₂ 0 0) h
    have hI00 : I₂ 0 0 = 1 := rfl
    have hI11 : I₂ 1 1 = 1 := rfl
    simp only [L, witnessL_00, hI00, hI11, Complex.ofReal_zero, Complex.ofReal_one] at h00
    norm_num at h00
  have hdrho_prop : ∀ u ∈ Set.Icc (0 : ℝ) 1, (drho u).trace = 0 ∧ drho u ≠ 0 := by
    intro _ _
    exact ⟨(mem_tracelessSubmodule_iff pauliZ).mp hpauliZ_tr, hpauliZ_ne⟩
  have hL_tr_all : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ X : Matrix (Fin 2) (Fin 2) ℂ, (L u X).trace = 0 := by
    intro u _ X
    dsimp only [L]
    rw [trace_fin2, witnessL_00, witnessL_11]
    ring
  have hL_tr_sub : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ∀ X ∈ tracelessSubmodule 2, L u X ∈ tracelessSubmodule 2 := by
    intro u hu X _
    exact (mem_tracelessSubmodule_iff _).mpr (hL_tr_all u hu X)
  have hL_pauliZ : ∀ u ∈ Set.Icc (0 : ℝ) 1, L u pauliZ = -pauliZ := by
    intro u _
    dsimp only [L]
    apply matrix_fin2_ext <;>
      simp only [witnessL_00, witnessL_01, witnessL_10, witnessL_11, Matrix.neg_apply,
        pauliZ_00, pauliZ_01, pauliZ_10, pauliZ_11] <;> ring
  have hL_ket01 : ∀ u ∈ Set.Icc (0 : ℝ) 1, L u ket0Bra1 = (-(1 / 100 : ℂ)) • ket0Bra1 := by
    intro u _
    dsimp only [L]
    apply matrix_fin2_ext <;>
      simp only [witnessL_00, witnessL_01, witnessL_10, witnessL_11, Matrix.smul_apply,
        smul_eq_mul, ket0Bra1_00, ket0Bra1_01, ket0Bra1_10, ket0Bra1_11] <;> ring
  have hL_ket10 : ∀ u ∈ Set.Icc (0 : ℝ) 1, L u ket1Bra0 = (-(1 / 100 : ℂ)) • ket1Bra0 := by
    intro u _
    dsimp only [L]
    apply matrix_fin2_ext <;>
      simp only [witnessL_00, witnessL_01, witnessL_10, witnessL_11, Matrix.smul_apply,
        smul_eq_mul, ket1Bra0_00, ket1Bra0_01, ket1Bra0_10, ket1Bra0_11] <;> ring
  have hV_eq_W : minimalInvariantSubspace L drho = W := by
    obtain ⟨_, hV_drho, _, hV_min⟩ :=
      partA1_minimal_invariant 2 L drho (fun u hu => (hdrho_prop u hu).1) hL_tr_sub
    apply le_antisymm
    · refine hV_min W (fun _ _ => Submodule.mem_span_singleton_self pauliZ) ?_
      intro u hu X hXW
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hXW
      rw [(L u).map_smul, hL_pauliZ u hu, smul_neg, ← neg_smul]
      exact Submodule.mem_span_singleton.mpr ⟨-c, rfl⟩
    · rw [Submodule.span_singleton_le_iff_mem]
      exact hV_drho 0 ⟨le_rfl, zero_le_one⟩
  have hV_ne_bot : minimalInvariantSubspace L drho ≠ ⊥ := by
    rw [hV_eq_W]
    intro h
    have hmem : pauliZ ∈ (⊥ : Submodule ℂ (Matrix (Fin 2) (Fin 2) ℂ)) :=
      h ▸ Submodule.mem_span_singleton_self pauliZ
    exact hpauliZ_ne ((Submodule.mem_bot ℂ).mp hmem)
  have hLsharp_tr : ∀ X ∈ tracelessSubmodule 2, Lsharp X ∈ tracelessSubmodule 2 := by
    intro X _
    dsimp only [Lsharp]
    rw [mem_tracelessSubmodule_iff, trace_fin2, witnessLsharp_00, witnessLsharp_11]
    ring
  have hinv_all : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ X ∈ tracelessSubmodule 2,
      L u (Lsharp X) = X ∧ Lsharp (L u X) = X := by
    intro u _ X hX
    have htr : X 0 0 + X 1 1 = 0 := by
      rw [← trace_fin2]
      exact (mem_tracelessSubmodule_iff X).mp hX
    have h11 : X 1 1 = -X 0 0 := by
      calc
        X 1 1 = -X 0 0 + (X 0 0 + X 1 1) := by ring
        _ = -X 0 0 := by rw [htr, add_zero]
    dsimp only [L, Lsharp]
    refine ⟨?_, ?_⟩
    · apply matrix_fin2_ext <;>
        simp only [witnessL_00, witnessL_01, witnessL_10, witnessL_11,
          witnessLsharp_00, witnessLsharp_01, witnessLsharp_10, witnessLsharp_11, h11] <;> ring
    · apply matrix_fin2_ext <;>
        simp only [witnessL_00, witnessL_01, witnessL_10, witnessL_11,
          witnessLsharp_00, witnessLsharp_01, witnessLsharp_10, witnessLsharp_11, h11] <;> ring
  have hL_inj : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ X ∈ tracelessSubmodule 2, L u X = 0 → X = 0 := by
    intro u hu X hX h0
    rw [← (hinv_all u hu X hX).2, h0, map_zero]
  have hray_global : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ X ∈ tracelessSubmodule 2, X ≠ 0 →
      lam_global ≤ hsRayleigh L u X := by
    intro u _ X hX hXne
    dsimp only [L, lam_global]
    rw [hsRayleigh, le_div_iff₀ (hsRayleigh_den_pos hXne), hsRayleigh_den_eq, hsRayleigh_num_eq u hX]
    linarith [Complex.normSq_nonneg (X 0 0), Complex.normSq_nonneg (X 1 1)]
  have hray_ket01 : ∀ u ∈ Set.Icc (0 : ℝ) 1, hsRayleigh L u ket0Bra1 = lam_global := by
    intro u _
    dsimp only [L, lam_global]
    rw [hsRayleigh, hsRayleigh_den_eq, hsRayleigh_num_eq u hket01_tr]
    simp only [ket0Bra1_00, ket0Bra1_01, ket0Bra1_10, ket0Bra1_11,
      Complex.normSq_zero, Complex.normSq_one]
    norm_num
  have hray_ket10 : ∀ u ∈ Set.Icc (0 : ℝ) 1, hsRayleigh L u ket1Bra0 = lam_global := by
    intro u _
    dsimp only [L, lam_global]
    rw [hsRayleigh, hsRayleigh_den_eq, hsRayleigh_num_eq u hket10_tr]
    simp only [ket1Bra0_00, ket1Bra0_01, ket1Bra0_10, ket1Bra0_11,
      Complex.normSq_zero, Complex.normSq_one]
    norm_num
  have hray_V : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ X ∈ minimalInvariantSubspace L drho, X ≠ 0 →
      Δ_V ≤ hsRayleigh L u X := by
    intro u _ X hXV hXne
    rw [hV_eq_W] at hXV
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hXV
    have hX_tr : c • pauliZ ∈ tracelessSubmodule 2 :=
      hW_le_tr (Submodule.mem_span_singleton.mpr ⟨c, rfl⟩)
    dsimp only [L, Δ_V]
    rw [hsRayleigh, le_div_iff₀ (hsRayleigh_den_pos hXne), hsRayleigh_den_eq,
      hsRayleigh_num_eq u hX_tr]
    simp only [Matrix.smul_apply, smul_eq_mul, pauliZ_01, pauliZ_10, mul_zero,
      Complex.normSq_zero]
    linarith
  have hray_pauliZ : ∀ u ∈ Set.Icc (0 : ℝ) 1, hsRayleigh L u pauliZ = Δ_V := by
    intro u _
    dsimp only [L, Δ_V]
    rw [hsRayleigh, hsRayleigh_den_eq, hsRayleigh_num_eq u hpauliZ_tr]
    simp only [pauliZ_00, pauliZ_01, pauliZ_10, pauliZ_11,
      Complex.normSq_zero, Complex.normSq_one, Complex.normSq_neg]
    norm_num
  have hgap_global : directionalGap (tracelessSubmodule 2) (hsRayleigh L) = lam_global := by
    have hmem : lam_global ∈ rayleighValues (tracelessSubmodule 2) (hsRayleigh L) :=
      ⟨0, ⟨le_rfl, zero_le_one⟩, ket0Bra1, hket01_tr, hket01_ne,
        (hray_ket01 0 ⟨le_rfl, zero_le_one⟩).symm⟩
    have hlb : ∀ v ∈ rayleighValues (tracelessSubmodule 2) (hsRayleigh L), lam_global ≤ v := by
      rintro v ⟨u, hu, X, hX, hXne, rfl⟩
      exact hray_global u hu X hX hXne
    exact le_antisymm (csInf_le ⟨lam_global, hlb⟩ hmem) (le_csInf ⟨lam_global, hmem⟩ hlb)
  have hgap_V : directionalGap (minimalInvariantSubspace L drho) (hsRayleigh L) = Δ_V := by
    have hpauliZ_V : pauliZ ∈ minimalInvariantSubspace L drho := by
      rw [hV_eq_W]
      exact Submodule.mem_span_singleton_self pauliZ
    have hmem : Δ_V ∈ rayleighValues (minimalInvariantSubspace L drho) (hsRayleigh L) :=
      ⟨0, ⟨le_rfl, zero_le_one⟩, pauliZ, hpauliZ_V, hpauliZ_ne,
        (hray_pauliZ 0 ⟨le_rfl, zero_le_one⟩).symm⟩
    have hlb : ∀ v ∈ rayleighValues (minimalInvariantSubspace L drho) (hsRayleigh L), Δ_V ≤ v := by
      rintro v ⟨u, hu, X, hX, hXne, rfl⟩
      exact hray_V u hu X hX hXne
    exact le_antisymm (csInf_le ⟨Δ_V, hlb⟩ hmem) (le_csInf ⟨Δ_V, hmem⟩ hlb)
  have hgrowth_ub : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ X ∈ tracelessSubmodule 2, X ≠ 0 →
      growth u X ≤ h_global := by
    intro u hu X hX hXne
    have hray := hray_global u hu X hX hXne
    dsimp only [growth, h_global, lam_global] at hray ⊢
    linarith
  have hgrowth_bdd : BddAbove (rayleighValues (tracelessSubmodule 2) growth) := by
    refine ⟨h_global, ?_⟩
    rintro v ⟨u, hu, X, hX, hXne, rfl⟩
    exact hgrowth_ub u hu X hX hXne
  have hgrowth_V : directionalGrowth (minimalInvariantSubspace L drho) growth = h_V := by
    have hpauliZ_V : pauliZ ∈ minimalInvariantSubspace L drho := by
      rw [hV_eq_W]
      exact Submodule.mem_span_singleton_self pauliZ
    have hmem : h_V ∈ rayleighValues (minimalInvariantSubspace L drho) growth := by
      refine ⟨0, ⟨le_rfl, zero_le_one⟩, pauliZ, hpauliZ_V, hpauliZ_ne, ?_⟩
      have hp := hray_pauliZ 0 ⟨le_rfl, zero_le_one⟩
      dsimp only [growth, h_V, Δ_V] at hp ⊢
      linarith
    have hub : ∀ v ∈ rayleighValues (minimalInvariantSubspace L drho) growth, v ≤ h_V := by
      rintro v ⟨u, hu, X, hXV, hXne, rfl⟩
      have hray := hray_V u hu X hXV hXne
      dsimp only [growth, h_V, Δ_V] at hray ⊢
      linarith
    exact le_antisymm (csSup_le ⟨h_V, hmem⟩ hub) (le_csSup ⟨h_V, hub⟩ hmem)
  have hgrowth_global : directionalGrowth (tracelessSubmodule 2) growth = h_global := by
    have hmem : h_global ∈ rayleighValues (tracelessSubmodule 2) growth := by
      refine ⟨0, ⟨le_rfl, zero_le_one⟩, ket0Bra1, hket01_tr, hket01_ne, ?_⟩
      have hk := hray_ket01 0 ⟨le_rfl, zero_le_one⟩
      dsimp only [growth, h_global, lam_global] at hk ⊢
      linarith
    have hub : ∀ v ∈ rayleighValues (tracelessSubmodule 2) growth, v ≤ h_global := by
      rintro v ⟨u, hu, X, hX, hXne, rfl⟩
      exact hgrowth_ub u hu X hX hXne
    exact le_antisymm (csSup_le ⟨h_global, hmem⟩ hub) (le_csSup hgrowth_bdd hmem)
  have hgrowth_lt :
      directionalGrowth (minimalInvariantSubspace L drho) growth <
        directionalGrowth (tracelessSubmodule 2) growth := by
    rw [hgrowth_V, hgrowth_global]
    dsimp only [h_V, h_global]
    norm_num
  have hgrowth_le :
      directionalGrowth (minimalInvariantSubspace L drho) growth ≤
        directionalGrowth (tracelessSubmodule 2) growth :=
    hgrowth_lt.le
  have hgrowth_global_le : directionalGrowth (tracelessSubmodule 2) growth ≤ h_global :=
    hgrowth_global.le
  have hT_pos : 0 < T := by dsimp only [T]; norm_num
  have hh_pos : 0 < h_V := by dsimp only [h_V]; norm_num
  have hD_pos : 0 < D_V := by dsimp only [D_V]; norm_num
  have hglobal_fail : T * lam_global < h_V := by dsimp only [T, lam_global, h_V]; norm_num
  have hdir_gap : h_V < T * Δ_V := by dsimp only [T, Δ_V, h_V]; norm_num
  have hdir_thresh : 2 * max h_V 0 ≤ T * Δ_V := by
    dsimp only [T, Δ_V, h_V]
    rw [max_eq_left (by norm_num : (0 : ℝ) ≤ 1)]
  have hs_mem : s ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp only [s]
    exact ⟨by norm_num, by norm_num⟩
  have hφ_cont : ContinuousOn φ (Set.Icc r s) :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
  have hφ_deriv : ∀ u ∈ Set.Ioo r s, HasDerivAt φ (φ' u) u := by
    intro u _
    have hlin : HasDerivAt (fun x : ℝ => -2 * (T * Δ_V - h_V) * (x - r))
        (-2 * (T * Δ_V - h_V)) u := by
      simpa only [mul_one] using
        ((hasDerivAt_id u).sub_const r).const_mul (-2 * (T * Δ_V - h_V))
    convert hlin.exp using 1
    dsimp only [φ']
    ring
  have hrem_pos : 0 < rem := by
    dsimp only [rem]
    have ha_pos : 0 < T * Δ_V - h_V := sub_pos.mpr hdir_gap
    rw [integral_exp_decay D_V (T * Δ_V - h_V) s ha_pos.ne']
    have hexp_lt : Real.exp (-(T * Δ_V - h_V) * s) < 1 := by
      rw [← Real.exp_zero]
      apply Real.exp_lt_exp.mpr
      dsimp only [T, Δ_V, h_V, s]
      norm_num
    have hsub_pos : 0 < 1 - Real.exp (-(T * Δ_V - h_V) * s) := sub_pos.mpr hexp_lt
    positivity
  exact ⟨L, drho, Lsharp, W, growth, T, lam_global, Δ_V, h_V, h_global, D_V, r, s, rem, φ, φ',
    rfl, hW_lt_tr, hket01_tr, hket01_not_W, hket10_tr, hket10_not_W,
    hL_ne, hdrho_prop, hL_tr_all, hL_tr_sub, hL_pauliZ, hL_ket01, hL_ket10,
    hV_eq_W, hV_ne_bot, hL_inj, hinv_all, hLsharp_tr,
    rfl, rfl, by dsimp only [lam_global, Δ_V]; norm_num,
    hray_global, hray_ket01, hray_ket10, hray_V, hray_pauliZ, hgap_global, hgap_V,
    hgrowth_ub, hgrowth_bdd, hgrowth_V, hgrowth_le, hgrowth_lt, hgrowth_global_le,
    hT_pos, hh_pos, hD_pos, hglobal_fail, hdir_gap, hdir_thresh,
    rfl, rfl, hs_mem, fun _ => rfl, hφ_cont, fun _ _ => Real.exp_nonneg _,
    hφ_deriv, fun _ _ => le_rfl, hrem_pos, le_rfl⟩

end QIMP.DirectionalGap
