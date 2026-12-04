import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Analysis.NormedSpace.OperatorNorm.Basic
import Mathlib.Analysis.NormedSpace.OperatorNorm.Prod
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral

/-!
# Locked Specification: Theorem `thm:ps-non-normal-adiabatic`
(Non-normal `O(1/T)` Adiabatic Theorem via `ε_0^{(1,sa)}(s)`)

Formalizes the complete mathematical core of Theorem `thm:ps-non-normal-adiabatic` from
Rosa-Ruiz, Scandi, Alhambra (*Adiabatic theorem for open systems*, Section 7.2),
with zero assumptions of detailed balance (GNS/KMS), normality, or semisimplicity
(explicitly accommodating Jordan blocks / Liouvillian Exceptional Points):

1. **Part A (`PartADrazinIdentities`) — Exact Calculus & Trace-Annihilation Identities:**
   On any real normed space `V` (modeling the Hermitian operator space `B^{sa}(H)`) equipped
   with a continuous linear trace functional `τ : V →L[ℝ] ℝ`, differentiates the stationarity
   identity `L_t(ρ_t) = 0`, unit-trace normalization `τ(ρ_t) = 1`, trace annihilation
   `τ(L_t X) = 0`, and Drazin inverse relations `L_t L_t^# = L_t^# L_t = I - P_t`, `P_t L_t^# = 0`
   (where `P_t X = τ(X) • ρ_t`) via `HasDerivAt` to prove from first principles:
   - subspace invariance `τ(L_s^# X) = 0`, `τ(L̇_s X) = 0`, `τ(L̈_s X) = 0`,
     and `τ(ρ̇_s) = τ(ρ̈_s) = τ(∂_s(L_s^# ρ̇_s)) = 0`;
   - `ρ̇_s = -L_s^# L̇_s(ρ_s)` and `L_s^# ρ̇_s = -(L_s^#)^2 L̇_s(ρ_s)`;
   - `ρ̈_s = -L_s^# L̈_s(ρ_s) - 2 L_s^# L̇_s(ρ̇_s)`;
   - `∂_s(L_s^# ρ̇_s) = -(L_s^#)^2 L̈_s(ρ_s) - 2 (L_s^#)^2 L̇_s(ρ̇_s) - L_s^# L̇_s(L_s^# ρ̇_s)`.

2. **Part B (`PartBPseudospectralNormBounds`) — Non-Normal Pseudospectral Stability &
   Exact Factor-of-3 `D_s^{(1)}` Bound:**
   On any nontrivial real normed space `E` (`[Nontrivial E]`, explicitly enforcing `dim H ≥ 2`
   so `T_0^{sa} ≠ {0}`) with bounded linear inverses `L₀, Lsharp : E →L[ℝ] E`
   (`Lsharp ∘ L₀ = id`, `L₀ ∘ Lsharp = id`) and `dL : E →L[ℝ] E`, proves:
   - `0 < ‖Lsharp‖` and `0 < eps0 Lsharp` (where `eps0 Lsharp := ‖Lsharp‖⁻¹`);
   - the pseudospectral stability lower bound `∀ X : E, eps0 Lsharp * ‖X‖ ≤ ‖L₀ X‖`;
   - `‖drho‖ ≤ ‖dL_rho‖ / eps0 Lsharp`, `‖Lsharp drho‖ ≤ ‖dL_rho‖ / (eps0 Lsharp) ^ 2`, and
   - `‖drazinDerivTerm Lsharp dL ddL_rho drho‖ ≤ dBound ‖ddL_rho‖ ‖dL‖ ‖dL_rho‖ (eps0 Lsharp)`.

3. **Part C (`PartCAdiabaticIntegralBound`) — Vector-Valued Bochner Integral Bound
   (Eq. `eq:ps-adiabatic-bound`):**
   On any nontrivial real Banach space `E` (`[CompleteSpace E] [Nontrivial E]`, modeling
   `(T_0^{sa}, ‖·‖_1)`), from the exact first-order adiabatic identity (`eq:ad-exact-first-order`),
   CPTP contractivity `‖U_T(s, r)‖ ≤ 1`, Drazin invertibility on `[0, s]`, Part A algebraic
   identities, and continuity guards on `[0, s]`, proves for every `T > 0` and `s ∈ [0, 1]`:
   ```
   ‖σ_T(s) - ρ_s‖ ≤ (1 / T) * (
     ‖L̇_s(ρ_s)‖ / ε_0(s)^2 +
     ‖L̇_0(ρ_0)‖ / ε_0(0)^2 +
     ∫ r in 0..s, D_r^{(1)}
   )
   ```

4. **Mandatory Non-Vacuity Witness (`WitnessProp`):**
   Exhibits a single coherent driven damped qubit (`V = ℝ × E`, `E = ℝ × (ℝ × ℝ)`) passing
   through an exact `2 × 2` Jordan-block Liouvillian Exceptional Point (LEP) at `t = 0`:
   `(B 0 + 3 • id) ≠ 0`, `(B 0 + 3 • id)² = 0`, strict pseudospectral excess
   `1 / 3 < ‖(B 0)⁻¹‖` (`eps0 < 3` despite spectral gap `3`), non-commuting `dB 0`,
   all three `D_0^{(1)}` terms strictly positive, and a strictly contractive non-zero
   Bochner integral witness on `[0, 1]` with `0 < ‖err‖`.
-/

namespace QIMP.PseudospectrumAdiabatic

open Filter Topology intervalIntegral

/-- Exact algebraic identity for `∂_s (L_s^# ρ̇_s)` on the traceless Hermitian subspace:
`∂_s (L_s^# ρ̇_s) = -(L_s^#)^2 L̈_s(ρ_s) - 2 (L_s^#)^2 L̇_s(ρ̇_s) - L_s^# L̇_s(L_s^# ρ̇_s)`. -/
def drazinDerivTerm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Lsharp dL : E →L[ℝ] E) (ddL_rho drho : E) : E :=
  -(Lsharp (Lsharp ddL_rho)) - (2 : ℝ) • Lsharp (Lsharp (dL drho)) - Lsharp (dL (Lsharp drho))

/-- Trace-norm pseudospectral threshold at `z = 0` restricted to the traceless Hermitian subspace:
`ε_0^{(1,sa)}(s) := ‖L_s^#|_{T_0^{sa}}‖_{1→1}^{-1}`. -/
noncomputable def eps0 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Lsharp : E →L[ℝ] E) : ℝ :=
  ‖Lsharp‖⁻¹

/-- Instantaneous second-order Drazin-derivative norm bound `D_s^{(1)}` from
Theorem `thm:ps-non-normal-adiabatic`:
`D_s^{(1)} = ‖L̈_s(ρ_s)‖_1 / ε_0(s)^2 + 3 * ‖L̇_s|_{T_0^{sa}}‖_{1→1} * ‖L̇_s(ρ_s)‖_1 / ε_0(s)^3`. -/
noncomputable def dBound (ddL_rho_norm dL_op_norm dL_rho_norm eps : ℝ) : ℝ :=
  ddL_rho_norm / eps ^ 2 + 3 * dL_op_norm * dL_rho_norm / eps ^ 3

/-- Part A — Exact calculus, subspace-invariance, and Drazin-derivative identities derived from
`HasDerivAt`, trace annihilation `τ(L_t X) = 0`, unit trace `τ(ρ_t) = 1`, stationarity
`L_t(ρ_t) = 0`, and the Drazin inverse axioms `L_t L_t^# = L_t^# L_t = I - P_t`, `P_t L_t^# = 0`. -/
def PartADrazinIdentities : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (τ : V →L[ℝ] ℝ)
    (L dL Lsharp : ℝ → (V →L[ℝ] V))
    (ddL_s : V →L[ℝ] V)
    (ρ dρ : ℝ → V)
    (ddρ_s w_s : V)
    (s : ℝ),
    (∀ᶠ t in nhds s, ∀ X : V, τ (L t X) = 0) →
    (∀ᶠ t in nhds s, L t (ρ t) = 0) →
    (∀ᶠ t in nhds s, τ (ρ t) = 1) →
    (∀ᶠ t in nhds s, ∀ X : V, L t (Lsharp t X) = X - τ X • ρ t) →
    (∀ᶠ t in nhds s, ∀ X : V, Lsharp t (L t X) = X - τ X • ρ t) →
    (∀ᶠ t in nhds s, ∀ X : V, τ (Lsharp t X) • ρ t = 0) →
    (∀ᶠ t in nhds s, HasDerivAt L (dL t) t) →
    HasDerivAt dL ddL_s s →
    (∀ᶠ t in nhds s, HasDerivAt ρ (dρ t) t) →
    HasDerivAt dρ ddρ_s s →
    HasDerivAt (fun t => Lsharp t (dρ t)) w_s s →
    (∀ X : V, τ (Lsharp s X) = 0) ∧
    (∀ X : V, τ (dL s X) = 0) ∧
    (∀ X : V, τ (ddL_s X) = 0) ∧
    τ (dρ s) = 0 ∧
    τ ddρ_s = 0 ∧
    τ w_s = 0 ∧
    dρ s = -(Lsharp s (dL s (ρ s))) ∧
    Lsharp s (dρ s) = -(Lsharp s (Lsharp s (dL s (ρ s)))) ∧
    ddρ_s = -(Lsharp s (ddL_s (ρ s))) - (2 : ℝ) • Lsharp s (dL s (dρ s)) ∧
    w_s = drazinDerivTerm (Lsharp s) (dL s) (ddL_s (ρ s)) (dρ s)

/-- Part B — Non-normal pseudospectral stability and exact factor-of-3 `D_s^{(1)}` norm bounds
on any nontrivial real normed space `E` (representing `(T_0^{sa}, ‖·‖_1)` for `dim H ≥ 2`). -/
def PartBPseudospectralNormBounds : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    (L₀ Lsharp dL : E →L[ℝ] E)
    (dL_rho ddL_rho drho : E),
    Lsharp.comp L₀ = ContinuousLinearMap.id ℝ E →
    L₀.comp Lsharp = ContinuousLinearMap.id ℝ E →
    drho = -(Lsharp dL_rho) →
    0 < ‖Lsharp‖ ∧
    0 < eps0 Lsharp ∧
    (∀ X : E, eps0 Lsharp * ‖X‖ ≤ ‖L₀ X‖) ∧
    ‖drho‖ ≤ ‖dL_rho‖ / eps0 Lsharp ∧
    ‖Lsharp drho‖ ≤ ‖dL_rho‖ / (eps0 Lsharp) ^ 2 ∧
    ‖drazinDerivTerm Lsharp dL ddL_rho drho‖ ≤ dBound ‖ddL_rho‖ ‖dL‖ ‖dL_rho‖ (eps0 Lsharp)

/-- Part C — Theorem `thm:ps-non-normal-adiabatic` (Eq. `eq:ps-adiabatic-bound`):
Exact vector-valued Bochner integral `O(1/T)` adiabatic bound on any nontrivial real Banach
space `E` under CPTP contractivity `‖U r‖ ≤ 1`, with zero assumptions of detailed balance,
normality, or semisimplicity. -/
def PartCAdiabaticIntegralBound : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Nontrivial E]
    (T s : ℝ)
    (L₀ Lsharp dL U : ℝ → (E →L[ℝ] E))
    (dL_rho ddL_rho drho w : ℝ → E)
    (err : E),
    0 < T →
    s ∈ Set.Icc (0 : ℝ) 1 →
    err = (1 / T) • (Lsharp s (drho s))
        - (1 / T) • (U 0 (Lsharp 0 (drho 0)))
        - (1 / T) • (∫ r in (0 : ℝ)..s, U r (w r)) →
    (∀ r ∈ Set.Icc (0 : ℝ) s, ‖U r‖ ≤ 1) →
    (∀ r ∈ Set.Icc (0 : ℝ) s, (Lsharp r).comp (L₀ r) = ContinuousLinearMap.id ℝ E) →
    (∀ r ∈ Set.Icc (0 : ℝ) s, (L₀ r).comp (Lsharp r) = ContinuousLinearMap.id ℝ E) →
    (∀ r ∈ Set.Icc (0 : ℝ) s, drho r = -(Lsharp r (dL_rho r))) →
    (∀ r ∈ Set.Icc (0 : ℝ) s, w r = drazinDerivTerm (Lsharp r) (dL r) (ddL_rho r) (drho r)) →
    ContinuousOn (fun r => U r (w r)) (Set.Icc (0 : ℝ) s) →
    ContinuousOn (fun r => dBound ‖ddL_rho r‖ ‖dL r‖ ‖dL_rho r‖ (eps0 (Lsharp r)))
      (Set.Icc (0 : ℝ) s) →
    ‖err‖ ≤ (1 / T) * (
      ‖dL_rho s‖ / (eps0 (Lsharp s)) ^ 2 +
      ‖dL_rho 0‖ / (eps0 (Lsharp 0)) ^ 2 +
      ∫ r in (0 : ℝ)..s, dBound ‖ddL_rho r‖ ‖dL r‖ ‖dL_rho r‖ (eps0 (Lsharp r))
    )

/-- Combined locked target proposition for Theorem `thm:ps-non-normal-adiabatic`. -/
def TargetProp : Prop :=
  PartADrazinIdentities ∧
  PartBPseudospectralNormBounds ∧
  PartCAdiabaticIntegralBound

/-- Mandatory non-vacuity witness obligation: exhibits a single coherent driven damped qubit
(`V = ℝ × (ℝ × (ℝ × ℝ))`, traceless Bloch space `E = ℝ × (ℝ × ℝ)`) passing through an exact
`2 × 2` Jordan-block Liouvillian Exceptional Point (LEP) at `t = 0`, simultaneously inhabiting
all hypotheses of Parts A, B, and C with:
- genuine non-semisimple Jordan block `(B 0 + 3 • id) ≠ 0`, `(B 0 + 3 • id)² = 0`;
- strict non-normal pseudospectral excess `1 / 3 < ‖Binv 0‖` (`eps0 (Binv 0) < 3`);
- non-commuting generator derivative `(B 0) ∘ (dB 0) ≠ (dB 0) ∘ (B 0)` and
  `(Binv 0) ∘ (dB 0) ≠ (dB 0) ∘ (Binv 0)`;
- all three terms of `drazinDerivTerm` strictly positive at `t = 0`;
- exact restriction compatibility between the 4D Hermitian space `V = ℝ × E` and 3D Bloch space `E`;
- strictly contractive non-zero propagator `0 < ‖U r‖ ≤ 1`, `‖U 0‖ < 1`, strictly positive
  Bochner integral `0 < ∫ r in 0..s, ‖U r (w r)‖`, and strictly positive tracking error `0 < ‖err‖`. -/
def WitnessProp : Prop :=
  let E := ℝ × (ℝ × ℝ)
  let V := ℝ × E
  ∃ (τ : V →L[ℝ] ℝ)
    (L dL Lsharp : ℝ → (V →L[ℝ] V))
    (ddL₀ : V →L[ℝ] V)
    (ρ dρ : ℝ → V)
    (ddρ₀ w₀ : V)
    (B dB Binv U : ℝ → (E →L[ℝ] E))
    (dL_rho ddL_rho drho w : ℝ → E)
    (T s : ℝ)
    (err : E),
    -- Trace functional and exact restriction compatibility between V = ℝ × E and E:
    (∀ (u : ℝ) (x : E), τ (u, x) = u) ∧
    (∀ (t : ℝ) (x : E), L t (0, x) = (0, B t x)) ∧
    (∀ (t : ℝ) (x : E), dL t (0, x) = (0, dB t x)) ∧
    (∀ (t : ℝ) (x : E), Lsharp t (0, x) = (0, Binv t x)) ∧
    dL 0 (ρ 0) = (0, dL_rho 0) ∧
    ddL₀ (ρ 0) = (0, ddL_rho 0) ∧
    dρ 0 = (0, drho 0) ∧
    w₀ = (0, w 0) ∧
    -- Part A hypotheses at s = 0 (with non-degenerate vectors):
    (∀ᶠ t in nhds (0 : ℝ), ∀ X : V, τ (L t X) = 0) ∧
    (∀ᶠ t in nhds (0 : ℝ), L t (ρ t) = 0) ∧
    (∀ᶠ t in nhds (0 : ℝ), τ (ρ t) = 1) ∧
    (∀ᶠ t in nhds (0 : ℝ), ∀ X : V, L t (Lsharp t X) = X - τ X • ρ t) ∧
    (∀ᶠ t in nhds (0 : ℝ), ∀ X : V, Lsharp t (L t X) = X - τ X • ρ t) ∧
    (∀ᶠ t in nhds (0 : ℝ), ∀ X : V, τ (Lsharp t X) • ρ t = 0) ∧
    (∀ᶠ t in nhds (0 : ℝ), HasDerivAt L (dL t) t) ∧
    HasDerivAt dL ddL₀ 0 ∧
    (∀ᶠ t in nhds (0 : ℝ), HasDerivAt ρ (dρ t) t) ∧
    HasDerivAt dρ ddρ₀ 0 ∧
    HasDerivAt (fun t => Lsharp t (dρ t)) w₀ 0 ∧
    ρ 0 ≠ 0 ∧ dρ 0 ≠ 0 ∧ ddρ₀ ≠ 0 ∧ w₀ ≠ 0 ∧
    -- Part B hypotheses & genuine non-normal 2×2 Jordan-block LEP at t = 0:
    B 0 + (3 : ℝ) • ContinuousLinearMap.id ℝ E ≠ 0 ∧
    (B 0 + (3 : ℝ) • ContinuousLinearMap.id ℝ E).comp
      (B 0 + (3 : ℝ) • ContinuousLinearMap.id ℝ E) = 0 ∧
    (1 / 3 : ℝ) < ‖Binv 0‖ ∧
    eps0 (Binv 0) < 3 ∧
    (B 0).comp (dB 0) ≠ (dB 0).comp (B 0) ∧
    (Binv 0).comp (dB 0) ≠ (dB 0).comp (Binv 0) ∧
    0 < ‖Binv 0 (Binv 0 (ddL_rho 0))‖ ∧
    0 < ‖(2 : ℝ) • Binv 0 (Binv 0 (dB 0 (drho 0)))‖ ∧
    0 < ‖Binv 0 (dB 0 (Binv 0 (drho 0)))‖ ∧
    0 < ‖drazinDerivTerm (Binv 0) (dB 0) (ddL_rho 0) (drho 0)‖ ∧
    -- Part C hypotheses & genuinely non-trivial contractive Bochner integral witness on [0, 1]:
    0 < T ∧
    s = 1 ∧
    s ∈ Set.Icc (0 : ℝ) 1 ∧
    err = (1 / T) • (Binv s (drho s))
        - (1 / T) • (U 0 (Binv 0 (drho 0)))
        - (1 / T) • (∫ r in (0 : ℝ)..s, U r (w r)) ∧
    (∀ r ∈ Set.Icc (0 : ℝ) s, 0 < ‖U r‖ ∧ ‖U r‖ ≤ 1) ∧
    ‖U 0‖ < 1 ∧
    (∀ r ∈ Set.Icc (0 : ℝ) s, (Binv r).comp (B r) = ContinuousLinearMap.id ℝ E) ∧
    (∀ r ∈ Set.Icc (0 : ℝ) s, (B r).comp (Binv r) = ContinuousLinearMap.id ℝ E) ∧
    (∀ r ∈ Set.Icc (0 : ℝ) s, drho r = -(Binv r (dL_rho r))) ∧
    (∀ r ∈ Set.Icc (0 : ℝ) s, w r = drazinDerivTerm (Binv r) (dB r) (ddL_rho r) (drho r)) ∧
    ContinuousOn (fun r => U r (w r)) (Set.Icc (0 : ℝ) s) ∧
    ContinuousOn (fun r => dBound ‖ddL_rho r‖ ‖dB r‖ ‖dL_rho r‖ (eps0 (Binv r)))
      (Set.Icc (0 : ℝ) s) ∧
    0 < ∫ r in (0 : ℝ)..s, ‖U r (w r)‖ ∧
    0 < ‖err‖

end QIMP.PseudospectrumAdiabatic
