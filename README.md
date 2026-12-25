# Projective Radial Projection Dichotomies ($\mathrm{PGL}_3(K)\cdot\mathbb{P}^2(F)$ vs. Lines) and Subcritical ($\beta+\gamma \le 1$) $ABC$ Sum-Product Theorems over $\mathbb{F}_q((t))$

**Author**: FWB1997 (ORCID `0009-0007-9713-4257`)  
**AI Assistance Disclosure**: Proof exploration, AMS-LaTeX drafting, deterministic numerical verification, and Lean 4.36.0 formalization were carried out collaboratively with Gemini 4 Neon under human mathematical direction, audit, and final responsibility.  
**License**: MIT (`LICENSE`)

---

## Overview

Over positive-characteristic local fields $K = \mathbb{F}_q((t))$ ($q = p^f$, $p \ge 2$ prime), both planar radial projections and asymmetric subcritical ($\beta + \gamma \le 1$) $ABC$ sum-product estimates encounter a parallel two-tier algebraic obstruction wall absent over $\mathbb{R}$ and $\mathbb{Q}_p$:

1. **Half-dimension barrier (proper closed subfields)**: Projective subfield planes $`g \cdot \mathbb{P}^2(F)`$ ($`g \in \mathrm{PGL}_3(K)`$, $`F \subsetneq K`$) in radial projections and twisted cross-ratio trees $`\mathcal{P}_{d, e_0, \gamma} / \mathcal{Q}_{d, e_0, \gamma}`$ in orthogonal projections.
2. **Strictly above half-dimension (truncated $`R_d`$-modules)**: Subspaces $`M_a \times M_b`$ ($3 \le a + b \le d$, such as $`M_2 \times M_1`$ over $`R_3`$) refute the Euclidean Orponen–Shmerkin–Wang radial bound while strictly beating half-dimension, and triples $`(M_{a+b-1}, M_a, M_b)`$ (notably $`(M_2, M_1, M_2)`$ over $`R_3`$ with $\gamma = 2/3 > 1/2$, automatically escaping all $`\mathcal{Q}/\mathcal{P}`$-trees) obstruct asymmetric subcritical $ABC$. Both obstructions vanish sharply above their linear-algebra ceilings ($\dim_{\mathrm{H}} W > 1$ via Grassmann fullness; $\beta + \gamma > 1$ via a 5-line 1D Plancherel baseline above the Bachoc–Serra–Zémor linear Kneser threshold).

### Main Results

- **Proposition 1.1 & Baseline Remark 1.2**: Exact elementary radial projection baselines (including Orponen $\beta > 1$, Liu $\beta \in (0, 1]$, tube-Frostman $\min(\beta, \kappa_A)$, and the one-line $`\kappa_B`$-pigeonhole bound), exact non-triviality window $`W_{\mathrm{rad}}(A, B) = \{\beta \in (0, 2) : \max(2\kappa_A, 2\kappa_B) \le \beta \le 2 - \alpha\}`$ (highlighting the unconditional regime $1 < \beta \le 2 - \alpha$ where $\kappa_B = \beta - 1 < \beta/2$ holds automatically for every $\beta$-Frostman measure on $B$), and the 5-line supercritical $\beta + \gamma > 1$ Parseval baseline isolating the true asymmetric subcritical region $`\mathcal{R}_{\mathrm{ABC}}`$.
- **Proposition 1.3 & Theorem 1.4 (Radial Obstructions & Three-Tier Classification)**: Explicit Zariski-dense projective subfield plane $`T(\mathcal{O}_F^2)`$ ($`T \in \mathrm{SL}_3(\mathcal{O}_K)`$) escaping all lines and affine proper subfield planes on every open ball while collapsing radial projections to exact cardinality $q^n + q^{n-1}$ at even scales $m = 2n$; global outside-point injectivity off $`\mathbb{P}^2(F)`$; and a sharp three-tier classification of $F$-linear subspaces $W \subset K^2$ valid in every characteristic $`p \ge 2`$ (supercritical Grassmann fullness, exact half-dimension equality iff $W = g \cdot H^2$ via explicit $F$-differential separability, and intermediate $`R_d`$-module refutations of Euclidean OSW).
- **Theorem 1.5 ($`\mathrm{PGL}_3(K)\cdot\mathbb{P}^2(F)`$-Avoiding Radial Projections)**: Single-scale and continuous Hausdorff radial projection bounds strictly beating $\beta/2$ via multiplicative Graph BSG + Plünnecke–Ruzsa $b$-elimination in $`(R_{m''})^\times`$, a characteristic-$`p`$-safe Vieta quadratic bridge, exact $`q^{\Delta_L}`$ depth-lift tree covering, and the characteristic-$`p`$ Bourgain projection theorem, together with deterministic sub-half families ($`C_D \times C_D`$ and the Cantor parabola $`\{(x, x^2) : x \in C_D\}`$) and a packing-dimension level-set split at $`\sigma_{\mathrm{high}} = 3/2 + \beta/4 < 2`$.
- **Proposition 1.6, Theorem 1.7, Proposition 1.8 & Theorem 1.9 (Subcritical $ABC$, Multiscale Switching & Box-Dimension $ABC$)**: Complete subcritical obstruction atlas inside $`\mathcal{R}_{\mathrm{ABC}}`$; asymmetric entropic PFR + Madiman greedy subgroup summation + exact constant-1 lower-triangular digit-entropy inequality (via $f$-tuple $`\mathbb{F}_p`$-basis rotation for general $`q = p^f`$); discrete $`Q`$-ary functional continuous Dyson–Mann theorem (effective formulation of Macbeath 1953) + prime-order circle Kneser unifying macroscopic–toric non-periodic regimes `(U1)` (with explicit $`\eta_{\mathrm{val}} = \Omega(\Delta^5/K^2)`$, genuine Markov pruning, and $i$-dependent omitted sets), decoupled Fourier-uniform regimes `(U2)` (exact main term $\frac{9}{128} > \frac{1}{16}$ with Frostman perturbation), and $`\mathbb{F}_p`$-subspace-avoiding regimes `(U3)`; multiscale $`R_2 \to R_3`$ switching self-destruction vs. nested $`R_4 \to R_2`$ (Prop. 1.8); and continuous box-dimension subcritical $ABC$ for Cantor unit sets $`1 + t C_D \subseteq \mathcal{O}_K^\times`$ valid for every prime power $q \ge 2$ (Thm. 1.9).

---

## Repository Layout & Exact Lean 4.36.0 Verification Inventory

The Lean 4.36.0 formalization totals **9,969 lines** across 6 files (`autoImplicit = false`, `relaxedAutoImplicit = false`, **0 `sorry`**, **0 `admit`**, **0 `native_decide`**, **0 custom axioms**, **0 compiler warnings**), importing Mathlib, `teorth/pfr`, and our three companion Lean 4.36.0 libraries (`charp-sumproduct-fourier`, `charp-projections-furstenberg`, `charp-entropy-inverse-dimension`, publicly archived preprints with Zenodo DOIs currently undergoing peer review, whose imported engines are compiled and kernel-checked from source). All **54 flagship exported declarations** in `lean/CharpRadialABC.lean` are audited via `#print axioms` to rely exclusively on `{propext, Classical.choice, Quot.sound}`.

| File | Lines | Scope (Honest Tier 1 Core) |
|---|---|---|
| [`lean/CharpRadialABC/RadialObstructions.lean`](lean/CharpRadialABC/RadialObstructions.lean) | 1,711 | $`\mathrm{SL}_3(\mathcal{O}_K)`$ radial equivariance, $`T(\mathcal{O}_F^2)`$ exact $q^n+q^{n-1}$ cardinality ($d=2$, even $m=2n$) & non-collinearity, outside-point injectivity at $p=(t,0)$, field-level Grassmann fullness, and $d=3$ contrast $`M_2 \times M_1`$ vs. $`M_2 \times M_2`$ (Prop. 1.3 & Thm. 1.4(i), (iii) Tier 1 core). |
| [`lean/CharpRadialABC/VietaRadialBridge.lean`](lean/CharpRadialABC/VietaRadialBridge.lean) | 2,133 | 4-tuple Fubini, Multiplicative Graph BSG + Plünnecke–Ruzsa $b$-elimination, Vieta $\Phi$ identity & characteristic-$`p`$ fiber/2D-Frostman bounds ($`q^{(4\kappa_B+1)r_0}`$), exact $`q^{\Delta_L}`$ tree-covering lift, post-frame Bourgain radial contradiction certifying acyclic $`\exists \delta_{\mathcal{P}}`$ outside $`\forall \kappa_{B,\min}, \varepsilon_{T,\min}`$ ($`c_* \le \delta_{\mathcal{P}}/16`$), and Cantor parabola / product slice $`\mathcal{P}`$-avoidance lemmas (Thm. 1.5(a) core & Thm. 1.5(b) Tier 1 core). |
| [`lean/CharpRadialABC/SupercriticalAndObstructions.lean`](lean/CharpRadialABC/SupercriticalAndObstructions.lean) | 1,527 | 5-line supercritical $\beta + \gamma > 1$ Parseval baseline, all three subcritical $ABC$ obstructions inside $`\mathcal{R}_{\mathrm{ABC}}`$, and multiscale $`R_2 \to R_3`$ self-destruction vs. nested $`R_4 \to R_2`$ (Rem. 1.2, Prop. 1.6, Prop. 1.8). |
| [`lean/CharpRadialABC/LowerTriangularDigitEntropy.lean`](lean/CharpRadialABC/LowerTriangularDigitEntropy.lean) | 1,492 | Madiman greedy subgroup summation (wired to asymmetric entropic PFR), exact constant-1 lower-triangular digit-entropy inequality (single-unit & $f$-tuple $`\mathbb{F}_p`$-basis rotation), universal $f=1$ prefix branching, and $`C_S`$ branching-loss bound (Thm. 1.7(a)). |
| [`lean/CharpRadialABC/SubcriticalABCEngines.lean`](lean/CharpRadialABC/SubcriticalABCEngines.lean) | 3,026 | Global-minimizer shift, discrete $`Q`$-ary functional continuous Dyson–Mann (wired to finite-scale Dyson–Mann), prime-order circle Kneser, and all three discrete subcritical $ABC$ engines `(U1)`-`(U3)` wired end-to-end to `madiman_greedy_subgroup_sum` and Thm. 1.7(a) with genuine Markov extraction, $i$-dependent `E_omit`, exact $(3/4)\Delta$ gap, and explicit $`\varepsilon_F`$ Frostman perturbation (Thm. 1.7(b)-(c)). |
| [`lean/CharpRadialABC.lean`](lean/CharpRadialABC.lean) | 80 | Root umbrella importing all 5 modules and auditing 54 flagship declarations with `#print axioms`. |
| [`paper/main.tex`](paper/main.tex) | 1,271 | Pure-ASCII `pdfLaTeX`-safe AMS-LaTeX manuscript with complete proofs, Honest Tier 1 / Tier 2 Table 1, C1-C10 Table 2, Open Problems 1-2, and 25 verified references. |
| [`paper/charp_radial_projections_abc.md`](paper/charp_radial_projections_abc.md) | 73 | Synchronized Markdown companion overview. |
| [`scripts/verify_radial_abc.py`](scripts/verify_radial_abc.py) | 842 | Deterministic dual-litmus numerical suite (`C1`-`C10`, Python stdlib only, 0 random seeds, approx. 0.9s). |
| [`scripts/verify_lean_audit.py`](scripts/verify_lean_audit.py) | 303 | Automated static + live `lake build`, `#print axioms`, pure-ASCII LaTeX, Markdown tilde, and privacy audit. |

Tier 2 analytic/continuous arguments (general $d \ge 2$ / arbitrary $p$ outside-point injectivity and Zariski escape in Prop. 1.3; continuous characteristic-$`p`$ differential separability for Thm. 1.4(ii) and general $`M_a \times M_b`$ in Thm. 1.4(iii); Steps 2-3 projective-frame adjugate valuation-shell reduction from raw $`R_m^2`$ in Thm. 1.5(a); full horizontal-slice and blow-up reductions in Thm. 1.5(b); Davies continuous Hausdorff upgrade Thm. 1.5(c); Erdős–Turán discrepancy input to `(U1)` and Cantor `(U3)` verification; and continuous box-dimension limit Thm. 1.9) are proved rigorously in `paper/main.tex` and explicitly distinguished in Table 1.

---

## Reproducing All Checks Locally

### Prerequisites
- Python 3.10+ (standard library only; **zero** third-party `pip` packages required)
- Lean 4.36.0 via `elan` (`lean/lean-toolchain` pins `leanprover/lean4:v4.36.0`)

### Commands

```bash
# 1. Run deterministic dual-litmus numerical suite (C1-C10, 0 random seeds, approx. 0.9s)
python3 scripts/verify_radial_abc.py

# 2. Run static hygiene audit (Lean tokens, pure-ASCII LaTeX, refs/cites, Markdown, privacy)
python3 scripts/verify_lean_audit.py --static-only

# 3. Fetch Mathlib cache, build the complete Lean 4.36.0 library, and audit all 54 #print axioms
cd lean && lake exe cache get && cd ..
python3 scripts/verify_lean_audit.py
```
