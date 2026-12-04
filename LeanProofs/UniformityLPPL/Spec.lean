import Mathlib.MeasureTheory.Integral.IntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Locked Specification: Sections `sec:uniformity-comparison` & `sec:liu-lppl`
(Local Uniformity + Linearization Error `⇒` LIU with Rate `λ/2`, and
LIU + Exponential Lieb–Robinson `⇒` LPPL with `ξ = 1/μ + v/λ`)

Formalizes both structural bridge sections from Rosa-Ruiz, Scandi, Alhambra
(*Adiabatic theorem for open systems*, Section 4):

1. **Part A — Section `sec:uniformity-comparison` (Local Uniformity + Linearization Error `⇒` LIU):**
   - `PartA_BoundarySign`: For every `s ∈ [0, 1]`, there exists a sign `σ ∈ {+1, -1}`
     (`σ = 1 ∨ σ = -1`) such that `s + σ * δ ∈ [0, 1]` for all `δ ∈ (0, 1/2]`.
   - `PartA_TaylorRemainderIntegral`: Exact second-order Taylor remainder weight
     `∫ u in (0 : ℝ)..δ, (δ - u) = δ ^ 2 / 2` for every `δ ≥ 0`.
   - `PartA_LocalUniformityToLIU`: Quantitative trade-off optimization showing that if
     `|val| ≤ opNorm * (C_A * exp (-lam * t) / δ + (M_A / 2) * δ)` holds for every
     `δ ∈ (0, min eps (1/2)]`, then setting `d := min eps (1/2) > 0` and
     `δ := d * exp (-lam * t / 2) ∈ (0, d]` yields LIU with rate `lam / 2`:
     `|val| ≤ (C_A / d + M_A * d / 2) * opNorm * exp (-(lam / 2) * t)`.

2. **Part B — Section `sec:liu-lppl` (LIU + Exponential Lieb–Robinson `⇒` LPPL):**
   With effective correlation length `xi mu v lam := 1 / mu + v / lam` and optimal balancing time
   `optimalTime mu v lam d := mu * d / (lam + mu * v)`:
   - `PartB_LiebRobinsonIntegralBound`: Exponential Lieb–Robinson integral upper bound
     `K_AB * opNorm * (∫ t in (0 : ℝ)..t_star, exp (-mu * (d - v * t))) ≤`
     `(K_AB / (mu * v)) * opNorm * exp (-mu * (d - v * t_star))` for all `t_star ≥ 0`.
   - `PartB_OptimalTimeBalancing`: For `d > 0`, `t_star := optimalTime mu v lam d > 0` satisfies
     the exact balancing identity `mu * (d - v * t_star) = lam * t_star` and
     `lam * t_star = d / xi mu v lam`.
   - `PartB_PointwiseLPPL`: Pointwise LPPL bound for all `d ≥ 0`:
     `derivNorm ≤ (C_A + K_AB / (mu * v)) * opNorm * exp (-d / xi mu v lam)`.
   - `PartB_IntegratedLPPL`: Integrated LPPL stability bound on `[0, 1]` for any continuous
     `derivNormFn` satisfying the uniform pointwise LPPL bound.
-/

namespace QIMP.UniformityLPPL

open intervalIntegral

/-- Effective LPPL correlation length `ξ := 1 / μ + v / λ`, combining the Lieb–Robinson spatial
decay length `1 / μ` and the LIU light-cone relaxation scale `v / λ`. -/
noncomputable def xi (mu v lam : ℝ) : ℝ :=
  1 / mu + v / lam

/-- Optimal cutoff time `t_* := μ * d / (λ + μ * v)` balancing the Lieb–Robinson light-cone
exponent `μ * (d - v * t_*)` against the LIU relaxation exponent `λ * t_*`. -/
noncomputable def optimalTime (mu v lam d : ℝ) : ℝ :=
  mu * d / (lam + mu * v)

/-- Part A.1 — Boundary sign lemma (`sec:uniformity-comparison`):
for every `s ∈ [0, 1]`, there exists a sign `σ ∈ {+1, -1}` (`σ = 1 ∨ σ = -1`) such that the
shifted point `s + σ * δ` remains inside `[0, 1]` for every step `δ ∈ (0, 1/2]`. -/
def PartA_BoundarySign : Prop :=
  ∀ s : ℝ, s ∈ Set.Icc (0 : ℝ) 1 →
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ δ : ℝ, δ ∈ Set.Ioc (0 : ℝ) (1 / 2) → s + σ * δ ∈ Set.Icc (0 : ℝ) 1

/-- Part A.2 — Exact second-order Taylor remainder weight (`sec:uniformity-comparison`):
for every `δ ≥ 0`, `∫ u in 0..δ, (δ - u) = δ^2 / 2`. Dividing by `δ > 0` produces the `(M_A / 2) * δ`
linearization error term in `PartA_LocalUniformityToLIU`. -/
def PartA_TaylorRemainderIntegral : Prop :=
  ∀ δ : ℝ, 0 ≤ δ → (∫ u in (0 : ℝ)..δ, (δ - u)) = δ ^ 2 / 2

/-- Part A.3 — Quantitative local-uniformity-to-LIU trade-off (`sec:uniformity-comparison`):
for `C_A > 0`, `M_A ≥ 0`, `lam > 0`, `eps > 0`, `opNorm ≥ 0`, `t ≥ 0`, and `val : ℝ`
(representing `Tr(O_A e^{t ℒ_s} ρ̇_s)`), if
`|val| ≤ opNorm * (C_A * exp (-lam * t) / δ + (M_A / 2) * δ)` holds for every
`δ ∈ (0, min eps (1/2)]`, then choosing `δ = min eps (1/2) * exp (-lam * t / 2)` establishes
LIU with rate `lam / 2`. -/
def PartA_LocalUniformityToLIU : Prop :=
  ∀ (C_A M_A lam eps opNorm t val : ℝ),
    0 < C_A →
    0 ≤ M_A →
    0 < lam →
    0 < eps →
    0 ≤ opNorm →
    0 ≤ t →
    (∀ δ : ℝ, δ ∈ Set.Ioc (0 : ℝ) (min eps (1 / 2)) →
      |val| ≤ opNorm * (C_A * Real.exp (-lam * t) / δ + (M_A / 2) * δ)) →
    |val| ≤ (C_A / min eps (1 / 2) + M_A * min eps (1 / 2) / 2) *
      opNorm * Real.exp (-(lam / 2) * t)

/-- Part B.1 — Exponential Lieb–Robinson integral bound (`sec:liu-lppl`):
for `K_AB ≥ 0`, `mu > 0`, `v > 0`, `d ≥ 0`, `opNorm ≥ 0`, and every `t_star ≥ 0`
(in particular every `t_star > 0`),
`K_AB * opNorm * ∫ t in 0..t_star, exp (-mu * (d - v * t)) ≤`
`(K_AB / (mu * v)) * opNorm * exp (-mu * (d - v * t_star))`. -/
def PartB_LiebRobinsonIntegralBound : Prop :=
  ∀ (K_AB mu v d opNorm t_star : ℝ),
    0 ≤ K_AB →
    0 < mu →
    0 < v →
    0 ≤ d →
    0 ≤ opNorm →
    0 ≤ t_star →
    K_AB * opNorm * (∫ t in (0 : ℝ)..t_star, Real.exp (-mu * (d - v * t))) ≤
      (K_AB / (mu * v)) * opNorm * Real.exp (-mu * (d - v * t_star))

/-- Part B.2 — Exact Lieb–Robinson / LIU balancing identity (`sec:liu-lppl`):
for `mu > 0`, `v > 0`, `lam > 0`, and `d > 0`, the cutoff time
`t_star := optimalTime mu v lam d = mu * d / (lam + mu * v)` is strictly positive and satisfies
`mu * (d - v * t_star) = lam * t_star = d / xi mu v lam`. -/
def PartB_OptimalTimeBalancing : Prop :=
  ∀ (mu v lam d : ℝ),
    0 < mu →
    0 < v →
    0 < lam →
    0 < d →
    0 < optimalTime mu v lam d ∧
    mu * (d - v * optimalTime mu v lam d) = lam * optimalTime mu v lam d ∧
    lam * optimalTime mu v lam d = d / xi mu v lam

/-- Part B.3 — Pointwise LPPL bound (`sec:liu-lppl`):
for all `C_A > 0`, `K_AB ≥ 0`, `mu > 0`, `v > 0`, `lam > 0`, `d ≥ 0`, `opNorm ≥ 0`, and `derivNorm : ℝ`,
if `derivNorm ≤ K_AB * opNorm * (∫ t in 0..t_star, exp (-mu * (d - v * t))) + C_A * opNorm * exp (-lam * t_star)`
for every `t_star ≥ 0`, then evaluating at `t_star = optimalTime mu v lam d ≥ 0` gives
`derivNorm ≤ (C_A + K_AB / (mu * v)) * opNorm * exp (-d / xi mu v lam)`. -/
def PartB_PointwiseLPPL : Prop :=
  ∀ (C_A K_AB mu v lam d opNorm derivNorm : ℝ),
    0 < C_A →
    0 ≤ K_AB →
    0 < mu →
    0 < v →
    0 < lam →
    0 ≤ d →
    0 ≤ opNorm →
    (∀ t_star : ℝ, 0 ≤ t_star →
      derivNorm ≤
        K_AB * opNorm * (∫ t in (0 : ℝ)..t_star, Real.exp (-mu * (d - v * t))) +
        C_A * opNorm * Real.exp (-lam * t_star)) →
    derivNorm ≤ (C_A + K_AB / (mu * v)) * opNorm * Real.exp (-d / xi mu v lam)

/-- Part B.4 — Integrated LPPL bound (`sec:liu-lppl`):
for any continuous instantaneous derivative norm `derivNormFn` on `[0, 1]` satisfying the uniform
pointwise LPPL bound `derivNormFn s ≤ (C_A + K_AB / (mu * v)) * exp (-d / xi mu v lam)`,
integrating over `s ∈ [0, 1]` yields
`∫ s in 0..1, derivNormFn s ≤ (C_A + K_AB / (mu * v)) * exp (-d / xi mu v lam)`. -/
def PartB_IntegratedLPPL : Prop :=
  ∀ (C_A K_AB mu v lam d : ℝ) (derivNormFn : ℝ → ℝ),
    0 < C_A →
    0 ≤ K_AB →
    0 < mu →
    0 < v →
    0 < lam →
    0 ≤ d →
    ContinuousOn derivNormFn (Set.Icc (0 : ℝ) 1) →
    (∀ s : ℝ, s ∈ Set.Icc (0 : ℝ) 1 →
      derivNormFn s ≤ (C_A + K_AB / (mu * v)) * Real.exp (-d / xi mu v lam)) →
    (∫ s in (0 : ℝ)..1, derivNormFn s) ≤
      (C_A + K_AB / (mu * v)) * Real.exp (-d / xi mu v lam)

/-- Combined locked target proposition for Sections `sec:uniformity-comparison` (Part A)
and `sec:liu-lppl` (Part B). -/
def TargetProp : Prop :=
  PartA_BoundarySign ∧
  PartA_TaylorRemainderIntegral ∧
  PartA_LocalUniformityToLIU ∧
  PartB_LiebRobinsonIntegralBound ∧
  PartB_OptimalTimeBalancing ∧
  PartB_PointwiseLPPL ∧
  PartB_IntegratedLPPL

/-- Mandatory non-vacuity witness obligation: exhibits a concrete, genuinely non-trivial
parameter regime (`C_A = 1, M_A = 2, K_AB = 1, mu = 1, v = 1, lam = 1, eps = 1, d = 2, opNorm = 1`,
yielding `xi = 2`, `optimalTime = 1 > 0`, `d / xi = 1 > 0`) simultaneously satisfying all
hypotheses of Part A and Part B strictly, with a boundary point `s = 1 ∈ [0, 1]`, strictly
positive time `t > 0`, strictly positive `val > 0`, strictly positive `derivNorm > 0`, and a
strictly positive continuous function `derivNormFn` on `[0, 1]`. -/
def WitnessProp : Prop :=
  ∃ (C_A M_A K_AB mu v lam eps d opNorm s t val derivNorm : ℝ)
    (derivNormFn : ℝ → ℝ),
    C_A = 1 ∧
    M_A = 2 ∧
    K_AB = 1 ∧
    mu = 1 ∧
    v = 1 ∧
    lam = 1 ∧
    eps = 1 ∧
    d = 2 ∧
    opNorm = 1 ∧
    0 < C_A ∧
    0 < M_A ∧
    0 < K_AB ∧
    0 < mu ∧
    0 < v ∧
    0 < lam ∧
    0 < eps ∧
    0 < d ∧
    0 < opNorm ∧
    -- Exact derived LPPL scales:
    xi mu v lam = 2 ∧
    optimalTime mu v lam d = 1 ∧
    0 < optimalTime mu v lam d ∧
    d / xi mu v lam = 1 ∧
    0 < d / xi mu v lam ∧
    -- Part A strictly non-trivial witness:
    s = 1 ∧
    s ∈ Set.Icc (0 : ℝ) 1 ∧
    0 < t ∧
    0 < val ∧
    (∀ δ : ℝ, δ ∈ Set.Ioc (0 : ℝ) (min eps (1 / 2)) →
      |val| < opNorm * (C_A * Real.exp (-lam * t) / δ + (M_A / 2) * δ)) ∧
    -- Part B strictly non-trivial witness:
    0 < derivNorm ∧
    (∀ t_star : ℝ, 0 ≤ t_star →
      derivNorm <
        K_AB * opNorm * (∫ u in (0 : ℝ)..t_star, Real.exp (-mu * (d - v * u))) +
        C_A * opNorm * Real.exp (-lam * t_star)) ∧
    ContinuousOn derivNormFn (Set.Icc (0 : ℝ) 1) ∧
    (∀ r : ℝ, r ∈ Set.Icc (0 : ℝ) 1 →
      0 < derivNormFn r ∧
      derivNormFn r < (C_A + K_AB / (mu * v)) * Real.exp (-d / xi mu v lam))

end QIMP.UniformityLPPL
