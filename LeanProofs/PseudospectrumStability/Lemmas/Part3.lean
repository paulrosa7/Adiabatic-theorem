import LeanProofs.PseudospectrumStability.Spec
import LeanProofs.PseudospectrumStability.Lemmas.Part1
import LeanProofs.PseudospectrumStability.Lemmas.TraceNorm
import LeanProofs.PseudospectrumStability.Lemmas.Part2
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Group.Submodule

/-!
# Part 3: Exact Equivalence with Physical GKSL Susceptibility (`Part3_GKSLSusceptibility`)

Proves Item 3 of Proposition `prop:ps-stability`:
1. `0 < ε₀_1sa` for `2 ≤ d`;
2. Differentiability (`HasDerivAt`) of `η ↦ ρ̃_η` at `η = 0` with exact derivative
   `-ℒ_s♯ (E ρ_s)`;
3. `depolarizingGKSL σ` is GKSL with `opNormTrace ≤ 1`;
4. Two-sided factor-2 equivalence `1 / (2 * ε₀_1sa) ≤ sSup S_susc ≤ 1 / ε₀_1sa`.
-/

open scoped ComplexOrder Matrix Topology

noncomputable section

namespace QIMP.PseudospectrumStability

/-- Abbreviation for the operator-norm Banach space `B(ℂ^d)`. -/
abbrev CLMMat (d : ℕ) :=
  EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)

/-- Linear equivalence `Mat d ≃ₗ[ℂ] CLMMat d` induced by `Matrix.toEuclideanCLM`. -/
def matToCLMEquiv (d : ℕ) : Mat d ≃ₗ[ℂ] CLMMat d where
  toFun := Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)
  invFun := (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)).symm
  left_inv := (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)).left_inv
  right_inv := (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)).right_inv
  map_add' := map_add (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ))
  map_smul' := map_smul (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ))

/-- The traceless subspace embedded as a submodule of `CLMMat d`. -/
def tracelessCLM (d : ℕ) : Submodule ℂ (CLMMat d) :=
  Submodule.map (matToCLMEquiv d).toLinearMap (tracelessSubspace d)

/-- Linear equivalence `tracelessSubspace d ≃ₗ[ℂ] tracelessCLM d`. -/
def tracelessCLMEquiv (d : ℕ) : tracelessSubspace d ≃ₗ[ℂ] tracelessCLM d :=
  (matToCLMEquiv d).submoduleMap (tracelessSubspace d)

/-- Isometric inclusion `tracelessCLM d →ₗᵢ[ℂ] CLMMat d`. -/
def tracelessCLMSubtypeLI (d : ℕ) : tracelessCLM d →ₗᵢ[ℂ] CLMMat d where
  toLinearMap := (tracelessCLM d).subtype
  norm_map' _ := rfl

lemma opNormTrace_zero {d : ℕ} : opNormTrace (0 : Mat d →ₗ[ℂ] Mat d) = 0 := by
  apply le_antisymm _ (opNormTrace_nonneg 0)
  rw [opNormTrace_le_iff]
  intro X _
  simp [traceNorm_zero]

/-- Step 1 of Item 3: strict positivity `0 < opNormTraceSa PL.drazinMap` for `2 ≤ d`. -/
lemma part3_opNormTraceSa_pos {d : ℕ} (hd : 2 ≤ d) (PL : PrimitiveLindbladian d) :
    0 < opNormTraceSa PL.drazinMap := by
  set W : Mat d := tracelessWitnessMat d
  have hW_tr : W.trace = 0 := tracelessWitnessMat_trace hd
  have hW_herm : W.IsHermitian := tracelessWitnessMat_isHermitian d
  have hW_ne : W ≠ 0 := tracelessWitnessMat_ne_zero hd
  have hW_pos : 0 < traceNorm W := (traceNorm_pos_iff W).mpr hW_ne
  set Y : Mat d := (((traceNorm W)⁻¹ : ℝ) : ℂ) • W
  have hY_tr : Y.trace = 0 := by simp [Y, Matrix.trace_smul, hW_tr]
  have hY_herm : Y.IsHermitian := by
    change ((((traceNorm W)⁻¹ : ℝ) : ℂ) • W)ᴴ = (((traceNorm W)⁻¹ : ℝ) : ℂ) • W
    simp [Matrix.conjTranspose_smul, hW_herm.eq]
  have hY_norm : traceNorm Y ≤ 1 := by
    rw [traceNorm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hW_pos), inv_mul_cancel₀ (ne_of_gt hW_pos)]
  have hY_ne : Y ≠ 0 := by
    intro h
    have h0 : traceNorm Y = 0 := by rw [h, traceNorm_zero]
    rw [traceNorm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hW_pos), inv_mul_cancel₀ (ne_of_gt hW_pos)] at h0
    norm_num at h0
  have hDY_ne : PL.drazinMap Y ≠ 0 := by
    intro h
    have hL := PL.L_drazinMap_of_trace_zero hY_tr
    rw [h, map_zero] at hL
    exact hY_ne hL.symm
  have hDY_pos : 0 < traceNorm (PL.drazinMap Y) := (traceNorm_pos_iff _).mpr hDY_ne
  exact lt_of_lt_of_le hDY_pos (le_opNormTraceSa hY_tr hY_herm hY_norm)

/-- Elementary derivative of any solution to `(1 + η M) (f η) = -η v₀` at `η = 0`,
pushed forward by a linear isometry `embed : V →ₗᵢ[ℂ] W` and shifted by `c₀ : W`. -/
lemma hasDerivAt_neumann_pert {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    (M : V →L[ℂ] V) (v0 : V) (c₀ : W) (embed : V →ₗᵢ[ℂ] W)
    (δ : ℝ) (hδ : 0 < δ)
    (hM : ∀ η : ℝ, |η| < δ → |η| * ‖M‖ ≤ 1 / 2)
    (f : ℝ → V)
    (hf : ∀ η : ℝ, |η| < δ → f η + (η : ℂ) • M (f η) = -((η : ℂ) • v0)) :
    HasDerivAt (fun η : ℝ => c₀ + embed (f η)) (embed (-v0)) 0 := by
  have hf0 : f 0 = 0 := by
    have h0 := hf 0 (by simpa using hδ)
    simpa using h0
  rw [hasDerivAt_iff_tendsto_slope_zero, ← tendsto_sub_nhds_zero_iff]
  have hbound : ∀ᶠ η : ℝ in 𝓝[≠] (0 : ℝ),
      ‖η⁻¹ • ((c₀ + embed (f (0 + η))) - (c₀ + embed (f 0))) - embed (-v0)‖ ≤
        |η| * (2 * ‖M‖ * ‖v0‖) := by
    have hmem_ball : Metric.ball (0 : ℝ) δ ∈ 𝓝[≠] (0 : ℝ) :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hδ)
    have hmem_ne : ({0}ᶜ : Set ℝ) ∈ 𝓝[≠] (0 : ℝ) := self_mem_nhdsWithin
    filter_upwards [hmem_ball, hmem_ne] with η hη_ball hη_ne
    have hη : |η| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hη_ball
    have hη_ne0 : η ≠ 0 := hη_ne
    have hMf_le : ‖(η : ℂ) • M (f η)‖ ≤ (1 / 2) * ‖f η‖ := by
      calc ‖(η : ℂ) • M (f η)‖
          ≤ ‖(η : ℂ)‖ * ‖M (f η)‖ := norm_smul_le _ _
        _ = |η| * ‖M (f η)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
        _ ≤ |η| * (‖M‖ * ‖f η‖) := mul_le_mul_of_nonneg_left (M.le_opNorm _) (abs_nonneg _)
        _ = (|η| * ‖M‖) * ‖f η‖ := by ring
        _ ≤ (1 / 2) * ‖f η‖ := mul_le_mul_of_nonneg_right (hM η hη) (norm_nonneg _)
    have hf_norm : ‖f η‖ ≤ 2 * |η| * ‖v0‖ := by
      have hfeq : f η = -((η : ℂ) • v0) - (η : ℂ) • M (f η) := eq_sub_of_add_eq (hf η hη)
      have h1 : ‖f η‖ ≤ ‖-((η : ℂ) • v0)‖ + ‖(η : ℂ) • M (f η)‖ := by
        conv_lhs => rw [hfeq]
        exact norm_sub_le (-((η : ℂ) • v0)) ((η : ℂ) • M (f η))
      have hv : ‖-((η : ℂ) • v0)‖ ≤ |η| * ‖v0‖ := by
        rw [norm_neg]
        calc ‖(η : ℂ) • v0‖ ≤ ‖(η : ℂ)‖ * ‖v0‖ := norm_smul_le _ _
          _ = |η| * ‖v0‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
      linarith
    have hslope_eq :
        η⁻¹ • ((c₀ + embed (f (0 + η))) - (c₀ + embed (f 0))) - embed (-v0) =
          embed (-(M (f η))) := by
      rw [zero_add, hf0, map_zero, add_zero, add_sub_cancel_left,
        ← Complex.coe_smul η⁻¹, ← embed.map_smul, ← embed.map_sub]
      congr 1
      have hrel : f η + (η : ℂ) • v0 = -((η : ℂ) • M (f η)) := by
        have h := hf η hη
        calc f η + (η : ℂ) • v0
            = (f η + (η : ℂ) • M (f η)) + (η : ℂ) • v0 - (η : ℂ) • M (f η) := by abel
          _ = -((η : ℂ) • v0) + (η : ℂ) • v0 - (η : ℂ) • M (f η) := by rw [h]
          _ = -((η : ℂ) • M (f η)) := by abel
      have hinv : ((η⁻¹ : ℝ) : ℂ) * (η : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, inv_mul_cancel₀ hη_ne0, Complex.ofReal_one]
      have hscaled := congrArg (fun u : V => ((η⁻¹ : ℝ) : ℂ) • u) hrel
      simp only [smul_add, smul_neg, smul_smul, hinv, one_smul] at hscaled
      rw [sub_neg_eq_add]
      exact hscaled
    rw [hslope_eq, embed.norm_map, norm_neg]
    calc ‖M (f η)‖ ≤ ‖M‖ * ‖f η‖ := M.le_opNorm _
      _ ≤ ‖M‖ * (2 * |η| * ‖v0‖) := mul_le_mul_of_nonneg_left hf_norm (norm_nonneg _)
      _ = |η| * (2 * ‖M‖ * ‖v0‖) := by ring
  have hlim0 : Filter.Tendsto (fun η : ℝ => |η| * (2 * ‖M‖ * ‖v0‖)) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have hcont : Continuous (fun η : ℝ => |η| * (2 * ‖M‖ * ‖v0‖)) :=
      continuous_abs.mul continuous_const
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  exact squeeze_zero_norm' hbound hlim0

/-- Step 2 of Item 3 (abstract normed space version): existence, uniqueness, and
differentiability at `η = 0` of the perturbed stationary operator `η ↦ ρ_pert η`. -/
lemma part3_deriv_aux {d : ℕ} (PL : PrimitiveLindbladian d)
    (E : Mat d →ₗ[ℂ] Mat d) (hE : IsTraceAnnihilating E)
    (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V]
    (e : tracelessSubspace d ≃ₗ[ℂ] V)
    (embed : V →ₗᵢ[ℂ] CLMMat d)
    (hembed : ∀ x : tracelessSubspace d,
      embed (e x) = Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) x.1) :
    ∃ (δ : ℝ) (ρ_pert : ℝ → Mat d),
      0 < δ ∧
      ρ_pert 0 = PL.ρ_s ∧
      (∀ η : ℝ, |η| < δ →
        (ρ_pert η).trace = 1 ∧
        (PL.L + (η : ℂ) • E) (ρ_pert η) = 0 ∧
        (∀ X : Mat d, X.trace = 1 → (PL.L + (η : ℂ) • E) X = 0 → X = ρ_pert η)) ∧
      HasDerivAt
        (fun η : ℝ => Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) (ρ_pert η))
        (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) (-(PL.drazinMap (E PL.ρ_s)))) 0 := by
  haveI : FiniteDimensional ℂ V := Module.Finite.equiv e
  haveI : CompleteSpace V := FiniteDimensional.complete ℂ V
  set A_V : V ≃L[ℂ] V := transportEquiv e PL.restricted
  set E_V : V →L[ℂ] V := transportEndo e (restrictTraceless E hE)
  set M : V →L[ℂ] V := A_V.symm.toContinuousLinearMap.comp E_V
  set b : V := e ⟨E PL.ρ_s, hE PL.ρ_s⟩
  set δ : ℝ := (2 * (‖M‖ + 1))⁻¹
  have hδ_pos : 0 < δ := by positivity
  have hηM_half : ∀ η : ℝ, |η| < δ → |η| * ‖M‖ ≤ 1 / 2 := by
    intro η hη
    have hM1 : 0 < ‖M‖ + 1 := by positivity
    have hlt : |η| * ‖M‖ < 1 / 2 := by
      calc |η| * ‖M‖ ≤ |η| * (‖M‖ + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        _ < δ * (‖M‖ + 1) := mul_lt_mul_of_pos_right hη hM1
        _ = 1 / 2 := by simp only [δ]; field_simp [ne_of_gt hM1]; ring
    exact le_of_lt hlt
  have hηM_lt : ∀ η : ℝ, |η| < δ → ‖-((η : ℂ) • M)‖ < 1 := by
    intro η hη
    rw [norm_neg]
    calc ‖(η : ℂ) • M‖ ≤ ‖(η : ℂ)‖ * ‖M‖ := norm_smul_le (η : ℂ) M
      _ = |η| * ‖M‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 1 / 2 := hηM_half η hη
      _ < 1 := by norm_num
  let U : (η : ℝ) → |η| < δ → (V →L[ℂ] V)ˣ :=
    fun η hη => Units.oneSub (-((η : ℂ) • M)) (hηM_lt η hη)
  let f : ℝ → V := fun η =>
    if hη : |η| < δ then
      -((↑(U η hη)⁻¹ : V →L[ℂ] V) ((η : ℂ) • A_V.symm b))
    else 0
  let ρ_pert : ℝ → Mat d := fun η => PL.ρ_s + (e.symm (f η)).1
  have hDrazin_eq :
      A_V.symm b = e ⟨PL.drazinMap (E PL.ρ_s), PL.drazinMap_trace_zero (E PL.ρ_s)⟩ := by
    have hsub : E PL.ρ_s - (E PL.ρ_s).trace • PL.ρ_s = E PL.ρ_s := by simp [hE PL.ρ_s]
    have h1 : PL.restricted.symm ⟨E PL.ρ_s, hE PL.ρ_s⟩ =
        ⟨PL.drazinMap (E PL.ρ_s), PL.drazinMap_trace_zero (E PL.ρ_s)⟩ := by
      apply Subtype.ext
      simp only [PrimitiveLindbladian.drazinMap, LinearMap.coe_mk, AddHom.coe_mk]
      congr 2
      exact Subtype.ext hsub.symm
    calc A_V.symm b = e (PL.restricted.symm ⟨E PL.ρ_s, hE PL.ρ_s⟩) :=
          transportEquiv_symm_apply e PL.restricted _
      _ = e ⟨PL.drazinMap (E PL.ρ_s), PL.drazinMap_trace_zero (E PL.ρ_s)⟩ := by rw [h1]
  have hf_eq : ∀ η : ℝ, |η| < δ → f η + (η : ℂ) • M (f η) = -((η : ℂ) • A_V.symm b) := by
    intro η hη
    have hfη : f η = -((↑(U η hη)⁻¹ : V →L[ℂ] V) ((η : ℂ) • A_V.symm b)) := by simp [f, hη]
    have hU_val : (U η hη : V →L[ℂ] V) = 1 + (η : ℂ) • M := by simp [U, sub_neg_eq_add]
    have hUUinv : (U η hη : V →L[ℂ] V) (f η) = -((η : ℂ) • A_V.symm b) := by
      rw [hfη, map_neg]
      change -(((U η hη : V →L[ℂ] V) * (↑(U η hη)⁻¹ : V →L[ℂ] V)) ((η : ℂ) • A_V.symm b)) = _
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one, ContinuousLinearMap.one_apply]
    rw [hU_val, ContinuousLinearMap.add_apply, ContinuousLinearMap.one_apply,
      ContinuousLinearMap.smul_apply] at hUUinv
    exact hUUinv
  have hρ0 : ρ_pert 0 = PL.ρ_s := by
    have h0 : |(0 : ℝ)| < δ := by simpa using hδ_pos
    simp [ρ_pert, f, h0]
  -- Characterization of stationary trace-1 operators for |η| < δ
  have hstat : ∀ η : ℝ, |η| < δ →
      (ρ_pert η).trace = 1 ∧
      (PL.L + (η : ℂ) • E) (ρ_pert η) = 0 ∧
      (∀ X : Mat d, X.trace = 1 → (PL.L + (η : ℂ) • E) X = 0 → X = ρ_pert η) := by
    intro η hη
    have hηE : IsTraceAnnihilating ((η : ℂ) • E) := fun X => by
      simp [LinearMap.smul_apply, Matrix.trace_smul, hE X]
    have hU_val : (U η hη : V →L[ℂ] V) = 1 + (η : ℂ) • M := by simp [U, sub_neg_eq_add]
    have hEη_eq : transportEndo e (restrictTraceless ((η : ℂ) • E) hηE) = (η : ℂ) • E_V := by
      ext v
      obtain ⟨y, rfl⟩ := e.surjective v
      rw [transportEndo_apply, ContinuousLinearMap.smul_apply, transportEndo_apply, ← map_smul]
      congr 1
    have hcharη : ∀ (X : Mat d) (hX_tr : X.trace = 1),
        (PL.L + (η : ℂ) • E) X = 0 ↔
          e ⟨X - PL.ρ_s, by
            change (X - PL.ρ_s).trace = 0
            simp [Matrix.trace_sub, hX_tr, PL.isDensity.2]⟩ = f η := by
      intro X hX_tr
      set hδX : (X - PL.ρ_s) ∈ tracelessSubspace d := by
        change (X - PL.ρ_s).trace = 0
        simp [Matrix.trace_sub, hX_tr, PL.isDensity.2]
      set δ_sub : tracelessSubspace d := ⟨X - PL.ρ_s, hδX⟩
      set x : V := e δ_sub
      have hX_split : X = PL.ρ_s + δ_sub.1 := by simp [δ_sub]
      have hLE_eq : (PL.L + (η : ℂ) • E) X =
          (PL.restricted δ_sub + restrictTraceless ((η : ℂ) • E) hηE δ_sub +
            ⟨((η : ℂ) • E) PL.ρ_s, hηE PL.ρ_s⟩).1 := by
        have hR : (PL.restricted δ_sub).1 = PL.L δ_sub.1 := rfl
        conv_lhs => rw [hX_split]
        simp only [LinearMap.add_apply, map_add, PL.stationary, zero_add, Submodule.coe_add,
          hR, restrictTraceless, LinearMap.coe_mk, AddHom.coe_mk]
        abel
      have hbη : e ⟨((η : ℂ) • E) PL.ρ_s, hηE PL.ρ_s⟩ = (η : ℂ) • b := by
        rw [← map_smul]
        congr 1
      have h0_iff : (PL.L + (η : ℂ) • E) X = 0 ↔ A_V x + (η : ℂ) • E_V x + (η : ℂ) • b = 0 := by
        rw [hLE_eq]
        constructor
        · intro h
          have hsub0 : PL.restricted δ_sub + restrictTraceless ((η : ℂ) • E) hηE δ_sub +
              ⟨((η : ℂ) • E) PL.ρ_s, hηE PL.ρ_s⟩ = 0 := Subtype.ext h
          have he0 := congrArg e hsub0
          simp only [map_add, map_zero] at he0
          rw [← transportEquiv_apply e PL.restricted δ_sub,
            ← transportEndo_apply e (restrictTraceless ((η : ℂ) • E) hηE) δ_sub,
            hEη_eq, hbη, ContinuousLinearMap.smul_apply] at he0
          exact he0
        · intro h
          have he0 : e (PL.restricted δ_sub + restrictTraceless ((η : ℂ) • E) hηE δ_sub +
              ⟨((η : ℂ) • E) PL.ρ_s, hηE PL.ρ_s⟩) = 0 := by
            simp only [map_add]
            rw [← transportEquiv_apply e PL.restricted δ_sub,
              ← transportEndo_apply e (restrictTraceless ((η : ℂ) • E) hηE) δ_sub,
              hEη_eq, hbη, ContinuousLinearMap.smul_apply]
            exact h
          exact congrArg Subtype.val (e.injective (he0.trans (map_zero e).symm))
      rw [h0_iff]
      have hfη : f η = -((↑(U η hη)⁻¹ : V →L[ℂ] V) ((η : ℂ) • A_V.symm b)) := by simp [f, hη]
      constructor
      · intro h
        have h1 : A_V.symm (A_V x + (η : ℂ) • E_V x + (η : ℂ) • b) = 0 := by rw [h, map_zero]
        simp only [map_add, map_smul, ContinuousLinearEquiv.symm_apply_apply] at h1
        have h2 : (U η hη : V →L[ℂ] V) x = -((η : ℂ) • A_V.symm b) := by
          rw [hU_val, ContinuousLinearMap.add_apply, ContinuousLinearMap.one_apply,
            ContinuousLinearMap.smul_apply]
          change x + (η : ℂ) • A_V.symm (E_V x) = -((η : ℂ) • A_V.symm b)
          exact eq_neg_of_add_eq_zero_left h1
        have h3 := congrArg (fun v => (↑(U η hη)⁻¹ : V →L[ℂ] V) v) h2
        dsimp only at h3
        have hUinvU : (↑(U η hη)⁻¹ : V →L[ℂ] V) ((U η hη : V →L[ℂ] V) x) = x := by
          change ((↑(U η hη)⁻¹ : V →L[ℂ] V) * (U η hη : V →L[ℂ] V)) x = x
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one, ContinuousLinearMap.one_apply]
        rw [hUinvU, map_neg] at h3
        exact h3.trans hfη.symm
      · intro hx
        have h1 : x + (η : ℂ) • A_V.symm (E_V x) = -((η : ℂ) • A_V.symm b) := by
          rw [hx]; exact hf_eq η hη
        have h2 := congrArg A_V h1
        simp only [map_add, map_smul, map_neg, ContinuousLinearEquiv.apply_symm_apply] at h2
        rw [h2, neg_add_cancel]
    have htr : (ρ_pert η).trace = 1 := by
      simp only [ρ_pert, Matrix.trace_add, PL.isDensity.2]
      rw [(e.symm (f η)).2, add_zero]
    have hst : (PL.L + (η : ℂ) • E) (ρ_pert η) = 0 := by
      rw [hcharη (ρ_pert η) htr]
      have hsub : (⟨ρ_pert η - PL.ρ_s, by
          change (ρ_pert η - PL.ρ_s).trace = 0
          simp [Matrix.trace_sub, htr, PL.isDensity.2]⟩ : tracelessSubspace d) = e.symm (f η) := by
        apply Subtype.ext
        simp [ρ_pert]
      rw [hsub, LinearEquiv.apply_symm_apply]
    refine ⟨htr, hst, ?_⟩
    intro X hX_tr hX_stat
    have hx := (hcharη X hX_tr).mp hX_stat
    have hsub : (⟨X - PL.ρ_s, by
        change (X - PL.ρ_s).trace = 0
        simp [Matrix.trace_sub, hX_tr, PL.isDensity.2]⟩ : tracelessSubspace d) = e.symm (f η) := by
      apply e.injective
      rw [hx, LinearEquiv.apply_symm_apply]
    have hval := congrArg Subtype.val hsub
    change X - PL.ρ_s = (e.symm (f η)).1 at hval
    calc X = PL.ρ_s + (X - PL.ρ_s) := by abel
      _ = PL.ρ_s + (e.symm (f η)).1 := by rw [hval]
  -- Derivative at η = 0 via `hasDerivAt_neumann_pert`
  have hFunEq :
      (fun η : ℝ => Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) (ρ_pert η)) =
        (fun η : ℝ => Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) PL.ρ_s + embed (f η)) := by
    funext η
    simp only [ρ_pert, map_add]
    congr 1
    have h2 := hembed (e.symm (f η))
    rw [LinearEquiv.apply_symm_apply] at h2
    exact h2.symm
  have hTargetEq :
      Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) (-(PL.drazinMap (E PL.ρ_s))) =
        embed (-(A_V.symm b)) := by
    rw [hDrazin_eq, map_neg, map_neg, hembed]
  have hHasDeriv :
      HasDerivAt
        (fun η : ℝ => Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) (ρ_pert η))
        (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) (-(PL.drazinMap (E PL.ρ_s)))) 0 := by
    rw [hFunEq, hTargetEq]
    exact hasDerivAt_neumann_pert M (A_V.symm b)
      (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) PL.ρ_s) embed δ hδ_pos hηM_half f hf_eq
  exact ⟨δ, ρ_pert, hδ_pos, hρ0, hstat, hHasDeriv⟩

/-- **Proposition `prop:ps-stability`, Item 3**: GKSL susceptibility equivalence. -/
theorem part3_gksl_susceptibility : Part3_GKSLSusceptibility := by
  intro d hd PL
  dsimp only
  set ε₀_1sa : ℝ := (opNormTraceSa PL.drazinMap)⁻¹
  set S_susc : Set ℝ :=
    {r : ℝ | ∃ E : Mat d →ₗ[ℂ] Mat d,
      IsGKSL E ∧ opNormTrace E ≤ 1 ∧ r = traceNorm (-(PL.drazinMap (E PL.ρ_s)))}
  have hOpSa_pos : 0 < opNormTraceSa PL.drazinMap := part3_opNormTraceSa_pos hd PL
  have hε₀_1sa_pos : 0 < ε₀_1sa := inv_pos.mpr hOpSa_pos
  have hDeriv :
      ∀ (E : Mat d →ₗ[ℂ] Mat d), IsGKSL E → opNormTrace E ≤ 1 →
        ∃ (δ : ℝ) (ρ_pert : ℝ → Mat d),
          0 < δ ∧
          ρ_pert 0 = PL.ρ_s ∧
          (∀ η : ℝ, |η| < δ →
            (ρ_pert η).trace = 1 ∧
            (PL.L + (η : ℂ) • E) (ρ_pert η) = 0 ∧
            (∀ X : Mat d, X.trace = 1 → (PL.L + (η : ℂ) • E) X = 0 → X = ρ_pert η)) ∧
          HasDerivAt
            (fun η : ℝ => Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) (ρ_pert η))
            (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) (-(PL.drazinMap (E PL.ρ_s)))) 0 :=
    fun E hE_gksl _ =>
      @part3_deriv_aux d PL E hE_gksl.isTraceAnnihilating
        (tracelessCLM d)
        (Submodule.normedAddCommGroup (tracelessCLM d))
        (Submodule.normedSpace (tracelessCLM d))
        (tracelessCLMEquiv d) (tracelessCLMSubtypeLI d) (fun _ => rfl)
  have hDepol : ∀ σ : Mat d, IsDensityMatrix σ →
      IsGKSL (depolarizingGKSL σ) ∧ opNormTrace (depolarizingGKSL σ) ≤ 1 :=
    fun σ hσ => ⟨depolarizingGKSL_isGKSL hσ, depolarizingGKSL_opNormTrace_le_one hσ⟩
  have hS_ne : S_susc.Nonempty :=
    ⟨0, 0, IsGKSL.zero, by simp [opNormTrace_zero], by simp [traceNorm_zero]⟩
  have hS_ub : ∀ r ∈ S_susc, r ≤ opNormTraceSa PL.drazinMap := by
    rintro r ⟨E, hE_gksl, hE_norm, rfl⟩
    rw [traceNorm_neg]
    have hEρ_tr : (E PL.ρ_s).trace = 0 := hE_gksl.isTraceAnnihilating PL.ρ_s
    have hEρ_herm : (E PL.ρ_s).IsHermitian := by
      change (E PL.ρ_s)ᴴ = E PL.ρ_s
      rw [hE_gksl.isHermiticityPreserving PL.ρ_s, PL.isDensity.1.isHermitian.eq]
    have hEρ_norm : traceNorm (E PL.ρ_s) ≤ 1 := by
      calc traceNorm (E PL.ρ_s)
          ≤ opNormTrace E * traceNorm PL.ρ_s := traceNorm_map_le_opNormTrace E PL.ρ_s
        _ = opNormTrace E * 1 := by rw [traceNorm_of_isDensityMatrix PL.isDensity]
        _ ≤ 1 := by linarith
    exact le_opNormTraceSa hEρ_tr hEρ_herm hEρ_norm
  have hS_bdd : BddAbove S_susc := ⟨opNormTraceSa PL.drazinMap, hS_ub⟩
  have hS_nonneg : 0 ≤ sSup S_susc :=
    le_csSup hS_bdd ⟨0, IsGKSL.zero, by simp [opNormTrace_zero], by simp [traceNorm_zero]⟩
  have hUpper : sSup S_susc ≤ 1 / ε₀_1sa := by
    rw [one_div, inv_inv]
    exact csSup_le hS_ne hS_ub
  have hLower : 1 / (2 * ε₀_1sa) ≤ sSup S_susc := by
    have hgoal : opNormTraceSa PL.drazinMap ≤ 2 * sSup S_susc := by
      apply csSup_le (opNormTraceSaSet_nonempty PL.drazinMap)
      rintro r ⟨Y, hY_tr, hY_herm, hY_norm, rfl⟩
      by_cases hY0 : Y = 0
      · simp only [hY0, map_zero, traceNorm_zero]
        linarith
      · obtain ⟨σ₁, σ₂, hσ₁, hσ₂, hY_eq⟩ :=
          jordan_decomposition_traceless_hermitian hY_tr hY_herm hY0
        have hdiff_depol :
            depolarizingGKSL σ₁ PL.ρ_s - depolarizingGKSL σ₂ PL.ρ_s =
              (1 / 2 : ℂ) • (σ₁ - σ₂) := by
          simp only [depolarizingGKSL, LinearMap.coe_mk, AddHom.coe_mk, PL.isDensity.2, one_smul]
          ext i j
          simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
          ring
        have hY_depol :
            Y = (traceNorm Y : ℂ) • (depolarizingGKSL σ₁ PL.ρ_s - depolarizingGKSL σ₂ PL.ρ_s) := by
          conv_lhs => rw [hY_eq]
          rw [hdiff_depol, smul_smul]
          congr 1
          push_cast
          ring
        have h1_mem : traceNorm (-(PL.drazinMap (depolarizingGKSL σ₁ PL.ρ_s))) ∈ S_susc :=
          ⟨depolarizingGKSL σ₁, depolarizingGKSL_isGKSL hσ₁,
            depolarizingGKSL_opNormTrace_le_one hσ₁, rfl⟩
        have h2_mem : traceNorm (-(PL.drazinMap (depolarizingGKSL σ₂ PL.ρ_s))) ∈ S_susc :=
          ⟨depolarizingGKSL σ₂, depolarizingGKSL_isGKSL hσ₂,
            depolarizingGKSL_opNormTrace_le_one hσ₂, rfl⟩
        have h1_le : traceNorm (PL.drazinMap (depolarizingGKSL σ₁ PL.ρ_s)) ≤ sSup S_susc := by
          rw [← traceNorm_neg]
          exact le_csSup hS_bdd h1_mem
        have h2_le : traceNorm (PL.drazinMap (depolarizingGKSL σ₂ PL.ρ_s)) ≤ sSup S_susc := by
          rw [← traceNorm_neg]
          exact le_csSup hS_bdd h2_mem
        calc traceNorm (PL.drazinMap Y)
            = traceNorm ((traceNorm Y : ℂ) •
                (PL.drazinMap (depolarizingGKSL σ₁ PL.ρ_s) -
                  PL.drazinMap (depolarizingGKSL σ₂ PL.ρ_s))) := by
              conv_lhs => rw [hY_depol]
              rw [map_smul, map_sub]
          _ = traceNorm Y * traceNorm (PL.drazinMap (depolarizingGKSL σ₁ PL.ρ_s) -
                PL.drazinMap (depolarizingGKSL σ₂ PL.ρ_s)) := by
              rw [traceNorm_smul, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg (traceNorm_nonneg Y)]
          _ ≤ traceNorm Y * (traceNorm (PL.drazinMap (depolarizingGKSL σ₁ PL.ρ_s)) +
                traceNorm (PL.drazinMap (depolarizingGKSL σ₂ PL.ρ_s))) :=
              mul_le_mul_of_nonneg_left (traceNorm_sub_le _ _) (traceNorm_nonneg Y)
          _ ≤ 1 * (sSup S_susc + sSup S_susc) := by
              have hsum_nn : 0 ≤ traceNorm (PL.drazinMap (depolarizingGKSL σ₁ PL.ρ_s)) +
                  traceNorm (PL.drazinMap (depolarizingGKSL σ₂ PL.ρ_s)) :=
                add_nonneg (traceNorm_nonneg _) (traceNorm_nonneg _)
              exact mul_le_mul hY_norm (add_le_add h1_le h2_le) hsum_nn zero_le_one
          _ = 2 * sSup S_susc := by ring
    have hEq : 1 / (2 * ε₀_1sa) = opNormTraceSa PL.drazinMap / 2 := by
      simp only [ε₀_1sa]
      field_simp [ne_of_gt hOpSa_pos]
    rw [hEq]
    linarith
  exact ⟨hε₀_1sa_pos, hDeriv, hDepol, hS_ne, hS_bdd, hLower, hUpper⟩

end QIMP.PseudospectrumStability

end
