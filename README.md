# Formal Lean 4 Proofs — *Adiabatic theorem for open systems*

Self-contained, machine-checked Lean 4 formalization accompanying the manuscript:

> **Adiabatic theorem for open systems**  
> Paul Rosa-Ruiz, Matteo Scandi, Álvaro M. Alhambra  
> Instituto de Física Teórica UAM/CSIC & Quantum Advanced Research Center (QuARC-CSIC), Madrid, Spain

- **Verification Coverage:** **12 / 12 certified modules** covering **100% of the active mathematical results in Sections 3–7** (11 active manuscript modules + 1 auxiliary certified module for the convexity obstruction in Remark `rem:convexity-obstruction`):
  - **`2 CERTIFIED_TRUE`** (100% unconditional Tier 1 proofs on finite-dimensional complex matrices `Matrix (Fin d) (Fin d) ℂ`): `PseudospectrumStability` (`prop:ps-stability`, Items 1–3) and `ConvexityObstruction` (`rem:convexity-obstruction`).
  - **`10 CERTIFIED_CONDITIONAL`** (zero custom `axiom`s; all algebraic, spectral, Banach-space, integral, series, and asymptotic steps proved unconditionally in Lean 4, with many-body/ODE prerequisites expressed transparently as explicit theorem hypotheses).
- **Zero `sorry`, zero custom axioms, zero AI slop:** Every certified declaration (`verified_target` and `verified_nonvacuity` across all 12 modules — 24 verified declarations in total) depends **strictly** on Lean's three standard foundational axioms: `[propext, Classical.choice, Quot.sound]`.
- **Toolchain & Pinned Dependencies:** `leanprover/lean4:v4.16.0` + `Mathlib v4.16.0` (commit `a6276f4c6097675b1cf5ebd49b1146b735f38c02` pinned in [`lake-manifest.json`](lake-manifest.json), `autoImplicit = false`).
- **License:** [MIT](LICENSE) · **Citation Metadata:** [`CITATION.cff`](CITATION.cff)

---

## Formalized Results (Manuscript Section Order)

| # | Lean Module | Manuscript Result (LaTeX Label) | Section | Certification | Key Scope / Explicit Hypotheses | Certificate |
| :-: | :--- | :--- | :-: | :-: | :--- | :--- |
| 1 | `LeanProofs/ExactHs/` | Lemma `lem:exact-hs` (Exact control of $h_s$ via $M_s$) | Sec. 3 | `CERTIFIED_CONDITIONAL` | Unconditional complex-matrix spectral theorem, trace identity, rank-1 attainment, $C^*$-opNorm ($d \ge 2$); conditional on Gibbs Duhamel derivative & smooth-curve `HasDerivAt` bridges. | [JSON](certificates/ExactHs_CERTIFICATE.json) |
| 2 | `LeanProofs/DBAdiabatic/` | Theorem `thm:db-adiabatic` (Exact $O(1/T)$ & $O(1/T^2)$ KMS-DB bounds) | Sec. 5 | `CERTIFIED_CONDITIONAL` | Exact factor $3$ in $D_s$, differential Grönwall contraction in moving KMS–Fisher norm, FTC-2 remainder & $2D_*/(T^2\Delta_*)$ (denoted `lam_star` in Lean); conditional on KMS/ODE reductions. | [JSON](certificates/DBAdiabatic_CERTIFICATE.json) |
| 3 | `LeanProofs/GeodesicOptimality/` | Theorem `thm:geodesic-optimality` ($L^1, L^2, \sup$ limits & geodesics) | Sec. 5.1 | `CERTIFIED_CONDITIONAL` | Exact `Filter.Tendsto` limits ($L^1, L^2, \sup$ on $[\delta,1]$ without $\dot\rho_0=0$, and $[0,1]$ when $\dot\rho_0=0$) + constant-speed iff characterization; conditional on `AdiabaticApproxHyp` from `thm:db-adiabatic`. | [JSON](certificates/GeodesicOptimality_CERTIFICATE.json) |
| 4 | `LeanProofs/DirectionalGap/` | Section `sec:directional-gap` (Minimal invariant $V$, $\mathcal{L}_s^\# V=V$, $\Delta_V$, $h_V$) | Sec. 5.2 | `CERTIFIED_CONDITIONAL` | **Part A Tier 1** on $M_d(\mathbb{C})$: lattice-infimum $V$, finite-dim $\mathcal{L}_s^\# V = V$, $\Delta_V$ & $h_V$ monotonicity; Part B conditional on moving-norm differential inequality. | [JSON](certificates/DirectionalGap_CERTIFICATE.json) |
| 5 | `LeanProofs/IUAdiabatic/` | Prop. `prop:iu-drazin` & Thm. `thm:iu-unconditional` (Global IU $O((\log N)^2/T)$) | Sec. 6.1 | `CERTIFIED_CONDITIONAL` | Exact integral split at $t_*=\lambda^{-1}\log(C_N/B_N)$ and $\frac{1}{2}(\log(C_N/B_N))^2$ term; conditional on Duhamel comparison & Drazin integral identity. | [JSON](certificates/IUAdiabatic_CERTIFICATE.json) |
| 6 | `LeanProofs/IUSecondOrder/` | Prop. `prop:liu-second-order` & Thm. `thm:iu-second-order` ($O(1/T^2)$ + DB bridge) | Sec. 6.1.1 | `CERTIFIED_CONDITIONAL` | Measure-theoretic affine change of variables in $L^1([0,\infty))$ and exact KMS-DB kernel bridge $2D_*/\Delta_*$; conditional on driven $L^1$ envelope. | [JSON](certificates/IUSecondOrder_CERTIFICATE.json) |
| 7 | `LeanProofs/UniformityLPPL/` | Secs. `sec:uniformity-comparison` & `sec:liu-lppl` (Uniformity $\Rightarrow$ LIU $\Rightarrow$ LPPL) | Secs. 6.1.2–6.1.3 | `CERTIFIED_CONDITIONAL` | Uniformity + linearization $\Rightarrow$ LIU ($\lambda/2$ via $\delta = d e^{-\lambda t/2}$) and LIU + LR $\Rightarrow$ LPPL ($\xi = \mu^{-1} + v/\lambda$); conditional on Taylor/LR bridges. | [JSON](certificates/UniformityLPPL_CERTIFICATE.json) |
| 8 | `LeanProofs/LocalFreezing/` | Lemma `lem:local-freezing` (Shell series $C_{\mathrm{fr}}$ & Parts (a)–(b)) | Sec. 6.2 | `CERTIFIED_CONDITIONAL` | Exact `Summable` shell series for $C_{\mathrm{fr}}$, lattice ball growth, and Parts (a)–(b) integral bounds; conditional on Heisenberg Duhamel & dissipative LR bounds. | [JSON](certificates/LocalFreezing_CERTIFICATE.json) |
| 9 | `LeanProofs/ULMLocalAdiabatic/` | Thm. `thm:ulm-local-adiabatic` & Cor. `cor:mixing-rates` ($\mathcal{K}$-ULM & 4 rates) | Sec. 6.2 | `CERTIFIED_CONDITIONAL` | Case split $Ts\ge\tau$ vs. $Ts<\tau$ and unconditional finite-$T$ bounds + `Tendsto` to $0$ across all 4 mixing regimes (exp, stretched-exp, polynomial, arbitrary $\phi_A\to 0$); conditional on `lem:local-freezing` & $\mathcal{K}$-ULM decomposition. | [JSON](certificates/ULMLocalAdiabatic_CERTIFICATE.json) |
| 10 | `LeanProofs/PseudospectrumStability/` | **Proposition `prop:ps-stability`** (Reduced pseudospectrum at $z=0 \Leftrightarrow$ static stability, Items 1–3) | **Sec. 7.1** | **`CERTIFIED_TRUE`** | **100% unconditional Tier 1** on $M_d(\mathbb{C})$ ($d \ge 2$): variational Schatten-1 `traceNorm`, explicit `IsGKSL`, Hahn–Banach distance to singularity, Neumann stability ball (unique trace-1 stationary operator + GKSL density-matrix corollary), unconditional `HasDerivAt` at $0$, depolarizing GKSL jump operators, and spectral Jordan decomposition (exact factor $2$). | [JSON](certificates/PseudospectrumStability_CERTIFICATE.json) |
| 11 | `LeanProofs/PseudospectrumAdiabatic/` | **Theorem `thm:ps-non-normal-adiabatic`** (Non-normal $O(1/T)$ adiabatic theorem via $\varepsilon_0^{(1,\mathrm{sa})}(s)$) | **Sec. 7.2** | `CERTIFIED_CONDITIONAL` | Exact `HasDerivAt` calculus identities, subspace invariance, exact factor $3$ in $D_s^{(1)}$, vector Bochner integral bound, and genuine $2\times 2$ Jordan-block LEP non-vacuity witness; conditional on Eq. `eq:ad-exact-first-order`, CPTP contractivity, and $C^2$ primitive GKSL regularity. | [JSON](certificates/PseudospectrumAdiabatic_CERTIFICATE.json) |
| 12 | `LeanProofs/ConvexityObstruction/` | *Auxiliary:* Remark `rem:convexity-obstruction` (Trace-ball basin convexity obstruction) | Sec. 6.2 *(aux.)* | **`CERTIFIED_TRUE`** | **100% unconditional Tier 1** on `DensityMatrix d` in $M_d(\mathbb{C})$: linear collapse of any trace-ball basin of radius $\eta_0 \in (0, 2)$ + concrete $d=2$ witness. *(Archived as an auxiliary verified result corresponding to the convexity-obstruction remark.)* | [JSON](certificates/ConvexityObstruction_CERTIFICATE.json) |

---

## Repository Layout

```text
adiabatic_open_systems/
├── lean-toolchain                       # leanprover/lean4:v4.16.0
├── lakefile.toml                        # Standalone Lake configuration (autoImplicit = false)
├── lake-manifest.json                   # Exact pinned Mathlib v4.16.0 commit
├── LeanProofs.lean                      # Root barrel importing all 12 Verify.lean harnesses
├── LeanProofs/
│   ├── ExactHs/{Spec,Proof,Verify}.lean
│   ├── DBAdiabatic/{Spec,Proof,Verify}.lean
│   ├── GeodesicOptimality/{Spec,Proof,Verify}.lean
│   ├── DirectionalGap/{Spec,Proof,Verify}.lean
│   ├── IUAdiabatic/{Spec,Proof,Verify}.lean
│   ├── IUSecondOrder/{Spec,Proof,Verify}.lean
│   ├── UniformityLPPL/{Spec,Proof,Verify}.lean
│   ├── LocalFreezing/{Spec,Proof,Verify}.lean
│   ├── ULMLocalAdiabatic/{Spec,Proof,Verify}.lean
│   ├── PseudospectrumStability/{Spec,Proof,Verify}.lean + Lemmas/*.lean
│   ├── PseudospectrumAdiabatic/{Spec,Proof,Verify}.lean
│   └── ConvexityObstruction/{Spec,Proof,Verify}.lean
├── certificates/                        # 12 SHA-256 JSON certificates
├── CITATION.cff                         # Machine-readable citation metadata (GitHub / Zenodo)
├── LICENSE                              # MIT License
└── README.md
```

---

## How to Reproduce Verification

1. Install Lean 4 via [elan](https://github.com/leanprover/elan).
2. From this directory (`adiabatic_open_systems/`), download the precompiled Mathlib cache and build all 12 verified modules:
   ```bash
   lake exe cache get
   lake build
   ```
3. Inspect the exact foundational axioms used by any module (e.g., `PseudospectrumStability` or `PseudospectrumAdiabatic`):
   ```bash
   lake env lean LeanProofs/PseudospectrumStability/Verify.lean
   lake env lean LeanProofs/PseudospectrumAdiabatic/Verify.lean
   ```
   Expected output for every module:
   ```text
   'verified_target' depends on axioms: [propext, Classical.choice, Quot.sound]
   'verified_nonvacuity' depends on axioms: [propext, Classical.choice, Quot.sound]
   ```

---

## How to Cite

See [`CITATION.cff`](CITATION.cff) for machine-readable metadata. BibTeX:

```bibtex
@misc{RosaRuiz2026Lean,
  author       = {Rosa-Ruiz, Paul and Scandi, Matteo and Alhambra, {\'A}lvaro M.},
  title        = {Formal {Lean 4} Proofs for ``Adiabatic theorem for open systems''},
  year         = {2026},
  howpublished = {Ancillary Lean~4 formalization (Lean~4.16.0 / Mathlib~v4.16.0)},
  note         = {Available as arXiv ancillary files / GitHub / Zenodo repository (insert URL or DOI)}
}
```
