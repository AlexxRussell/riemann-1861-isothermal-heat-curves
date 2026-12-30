# Isothermal Curve Systems for the Three-Dimensional Heat Equation: Riemann's 1861 Paris Prize Problem

**Alexander J. D. Russell** · [ORCID 0009-0005-1759-4460](https://orcid.org/0009-0005-1759-4460) · Version 2.0.0 · 30 December 2026 · Zenodo DOI (v1.0.0): [10.5281/zenodo.25711838](https://doi.org/10.5281/zenodo.25711838)

[Read the paper (PDF)](paper/heat1861.pdf) · [LaTeX source](paper/heat1861.tex) · [Symbolic verification scripts](code/) · [Citation metadata](CITATION.cff) · [Zenodo metadata](ZENODO_METADATA.json)

## Main Results

In 1858 the Paris Academy of Sciences asked for all thermal states $u(x,t)$ of a homogeneous three-dimensional solid ($u_t = \Delta u$) whose isothermal curves persist for all time, so that $u(x,t) = F(t,\alpha(x),\beta(x))$ with $\nabla\alpha,\nabla\beta$ linearly independent and $\dim\operatorname{span}_t\{\nabla u(x,t)\} = 2$ at every point of an open ball $B \subset \mathbb{R}^3$. Riemann's 1861 memoir introduced the curvature tensor while splitting the reduced heat equation along each isothermal curve into $m \in \{1,2,3,4\}$ label-only equations, but left the calculations unwritten; Weber (1892) proved $m = 1$, and Zaremba (1889) stopped at partial families for $m = 2$ and noted serious obstacles in $m = 3$. Addressing all four parts of Question 9 of *Forgotten Open Questions I*, we prove:

1. **Homogeneous sextics and quartic uniqueness (Question 9.4, Theorem 1.1):** Complete explicit classification into six normal-form families of all real homogeneous degree-6 polynomials $v(x,y,z)$ with $\operatorname{rank}(\nabla v, \nabla\Delta v, \nabla\Delta^2 v) \le 2$ everywhere, together with a two-measurement uniqueness dichotomy over a prescribed homogeneous quartic.
2. **Classification of $m = 2$ curve systems (Question 9.2, Theorem 1.2):** Complete resolution under both connected-arc ($m_{\mathrm{loc}} = 2$) and full-fibre ($m_{\mathrm{glob}} = 2$) conventions via the intrinsic four-regime partition by $\operatorname{sgn}(\det W_{\mathrm{sym}})$:
   - Global six-family rank-one classification on a ball (Plane, Sphere, Circular Cylinder 2a with exact admissibility, the nonseparable Circular Cylinder 2b $q_2 = \arg(Z + i\sin\theta)$, and the exact four-dimensional translation families `T3` and `T4`).
   - Definite complex-potential models, the Fibre Lemma, the $R_{\mathrm{op}} = 0$ versus six-dimensional dichotomy, and a zero-quadrature finite-chain local parametrization tree ($n_{\mathrm{st}} = 46/47/55$) exhausting all local germs on a dense open subset with exact $R_{\mathrm{op}}$ and Euclidean symmetry filters.
   - Sharp cyclic witness bound $2 \le d \le 6$ in the indefinite and nonproportional definite regimes, complete nine-family global quadratic classification (including the ninth family **S**, sphere plus off-centre cylinder) with automatic global descent, and explicit separation of $m_{\mathrm{loc}} \equiv 1$ from $m_{\mathrm{glob}} = 2$.
3. **Rank-2 Helmholtz eigenfunction triples (Question 9.3, Theorem 1.3):** Exhaustive five-class partition of real rank-2 triples $(\Phi_1,\Phi_2,\Phi_3)$ with distinct eigenvalues on a ball ($m \le 3$ for nonconstant modes), global descriptions for Classes 1 to 3, solid-harmonic Helmholtz expansions on $B_R(0)$, rational Frobenius jet closures on $89/85/84/83$ coordinates for $m = 2$, finite line constructions at orders $12$ ($r \in \{0,2\}$) and $(4,6)$ ($r = 0$) for $m = 3$, explicit constant-$\ell$ families including the irreducible cubic $c = 2ab - \frac{4}{3}a^3$, and verified witnesses across all five classes and ranks $m \in \{1,2,3,4\}$.
4. **All spanning heat flows on a ball (Question 9.1, Theorem 1.4):** Global real-analytic label surface $M_H = B/H$ and its planar embedding criterion, generic rank classification $M_{\mathrm{gen}} \in \{1,2,3,4\}$ including the corrected weighted-cone $m = 3$ classification $u = HF(s,t) + c$ on balls in $\{y > 0\}$ (exact jet-spanning criterion, everywhere-spanning four-mode analytic witness $F(z,t) = \sum_{k=1}^{4} e^{kz + 2k^2 t}$, and exact $s \ne 0$ spanning domain for the Gaussian profile) and the global affine theorem for $M_{\mathrm{gen}} = 4$, an exact Hilbert-space linear parametrization $V(q) = \bigcup_{\mathrm{w}} \mathcal{T}_{\mathrm{w}}(\mathcal{H}_{\mathrm{w}})$ via coisometries, two global-only obstructions, and fixed-system spanning criteria on $P(TM_q)$.

## What Changed in Version 2.0.0

- **2,759-file Lean 4.37.1 formalization:** Expanded the formalization from the 10-module Lean 4.33.1 sextic proof of v1.0.0 to **2,759 Lean 4.37.1 `module`-mode files** (**220,463 lines** across `Heat/Flows/`, `Heat/Helmholtz/`, `Heat/Global/`, `Flows.lean`, and `Referee.lean`), verified with **13,507 Lake build jobs**, zero errors, zero warnings, fresh kernel replay via `lake env leanchecker --fresh -v Referee`, and **756 distinct `#print axioms` checks** strictly within `{propext, Classical.choice, Quot.sound}` (see the `palomar` branch for the standalone Palomar Registry submission package).
- **Weighted-cone correction (Theorem 1.4 and Section 6):** Formalization sharpened the spanning quantifier for $u = HF(s,t) + c$ on balls in $\{y > 0\}$ to the exact jet-spanning condition $F(z,t)F_s(z,v) - F_s(z,t)F(z,v) \ne 0$, distinguishing the everywhere-spanning four-mode analytic flow from the Gaussian profile (which spans precisely where $s(x) \ne 0$).
- **Embedded vector figures and metadata:** Rebuilt `paper/fibres.pdf` and `paper/cone.pdf` with embedded fonts and complete PDF metadata.

## Reproducing the Independent Verifications

### 1. Stock Lean 4.37.1 Formalization

The 2,759-file Lean 4.37.1 formalization (`leanprover/lean4:v4.37.1`, commit `6be762c4573d467cf3159beda61a8e74cc269a36`; Mathlib `v4.37.1`, commit `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`) builds cleanly and passes fresh kernel replay:

```bash
lake build Referee
lake env leanchecker --fresh -v Referee
```

### 2. Python Symbolic and Interval-Arithmetic Checks (`code/`)

All 10 exact rational/SymPy scripts (`code/*.py`) and all 41 standalone symbolic and outward-rounded interval-arithmetic checks (`code/checks/check_*.py`) can be re-executed in both normal and `-O` modes using Python 3 with `sympy` and `mpmath`:

```bash
python3 -B code/replay_all.py
```

Total runtime is approximately 90 seconds on Apple silicon, checking SHA-256 digests and passing all assertions in both normal and `-O` modes with exit code 0.

### 3. Rebuilding the Figures and Manuscript (`paper/`)

To regenerate the vector figures (`paper/fibres.pdf` and `paper/cone.pdf`, requires `matplotlib`) and compile the manuscript (`paper/heat1861.pdf` with Tectonic):

```bash
python3 paper/figures.py
(cd paper && tectonic -C -r 3 heat1861.tex)
```

## Verification Scope

The 2,759-file Lean 4.37.1 formalization verifies Question 9.4 in full (`Referee.sextics`, `Referee.sextics_projector`, `Referee.quartic`), the weighted-cone classification and both counterexamples (`Referee.weighted_classification`, `Referee.weighted_cone`, `Referee.weighted_gaussian`), Question 9.3 across all five classes, solid-harmonic Helmholtz expansions, rational Frobenius closures, finite line constructions, and explicit witnesses (`Referee.helmholtz_*`), and Question 9.2 / 9.1 core results including spatial analyticity, fixed-order Gevrey-2 bounds, global nine-family quadratic classification, global rank-one (`T3`/`T4`, Case A/B) results, reduced rank-six and cyclic witnesses, coisometry synthesis (`Referee.rows`), global obstructions, fixed-system criteria, complex potentials, the $C^1$ integral nonvanishing criterion, uniform ray-reach series with normal convergence, and the order-4 prolongation rank-30 theorem. Specific analytic items that remain proved in the written manuscript (`paper/heat1861.pdf`) rather than formally internalized in this checkpoint are stated explicitly in the *Verification scope* section of the paper.

## Acknowledgements and Use of Automated Tools

Automated reasoning tools and large language models were used to assist with proof search, computational verification, manuscript preparation, and Lean 4 formalization. All mathematical definitions, arguments, and statements remain the sole responsibility of the author. The formal theorems listed above were independently verified with the unmodified stock Lean 4.37.1 kernel and `leanchecker --fresh` using only the standard axioms, alongside deterministic Python/SymPy replay scripts.

## License

Dual license: CC-BY-4.0 for the manuscript, figures, and explanatory prose; MIT for the Lean 4 formalization, Python verification scripts, and figure generator (see [LICENSE](LICENSE)).

**Zenodo DOI:** [`10.5281/zenodo.25781750`](https://doi.org/10.5281/zenodo.25781750)
