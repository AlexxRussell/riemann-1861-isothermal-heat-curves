# Isothermal Curve Systems for the Three-Dimensional Heat Equation: Riemann's 1861 Paris Prize Problem

**Alexander J. D. Russell** · [ORCID 0009-0005-1759-4460](https://orcid.org/0009-0005-1759-4460) · Version 1.0.0 · Zenodo DOI: [10.5281/zenodo.25711838](https://doi.org/10.5281/zenodo.25711838)

[Read the paper (PDF)](paper/heat1861.pdf) · [LaTeX source](paper/heat1861.tex) · [Lean 4.33.1 formalization](lean/) · [Symbolic verification scripts](code/) · [Citation metadata](ZENODO_METADATA.json)

## Main Results

In 1858 the Paris Academy of Sciences asked for all thermal states $u(x,t)$ of a homogeneous three-dimensional solid ($u_t = \Delta u$) whose isothermal curves persist for all time, so that $u(x,t) = F(t,\alpha(x),\beta(x))$ with $\nabla\alpha,\nabla\beta$ linearly independent and $\dim\operatorname{span}_t\{\nabla u(x,t)\} = 2$ at every point of an open ball $B \subset \mathbb{R}^3$. Riemann's 1861 memoir introduced the curvature tensor while splitting the reduced heat equation along each isothermal curve into $m \in \{1,2,3,4\}$ label-only equations, but left the calculations unwritten; Weber (1892) proved $m = 1$, and Zaremba (1889) stopped at partial families for $m = 2$ and noted serious obstacles in $m = 3$. Addressing all four parts of Question 9 of *Forgotten Open Questions I*, we prove:

1. **Homogeneous sextics and quartic uniqueness (Question 9.4, Theorem 1.1):** Complete explicit classification into six normal-form families of all real homogeneous degree-6 polynomials $v(x,y,z)$ with $\operatorname{rank}(\nabla v, \nabla\Delta v, \nabla\Delta^2 v) \le 2$ everywhere, together with a two-measurement uniqueness dichotomy over a prescribed homogeneous quartic, formally verified in unmodified stock Lean `4.33.1`.
2. **Classification of $m = 2$ curve systems (Question 9.2, Theorem 1.2):** Complete resolution under both connected-arc ($m_{\mathrm{loc}} = 2$) and full-fibre ($m_{\mathrm{glob}} = 2$) conventions via the intrinsic four-regime partition by $\operatorname{sgn}(\det W_{\mathrm{sym}})$:
   - Global six-family rank-one classification on a ball (Plane, Sphere, Circular Cylinder 2a with exact admissibility, the nonseparable Circular Cylinder 2b $q_2 = \arg(Z + i\sin\theta)$, and the exact four-dimensional translation families `T3` and `T4`).
   - Definite complex-potential models, the Fibre Lemma, the $R_{\mathrm{op}} = 0$ versus six-dimensional dichotomy, and a zero-quadrature finite-chain local parametrization tree ($n_{\mathrm{st}} = 46/47/55$) exhausting all local germs on a dense open subset with exact $R_{\mathrm{op}}$ and Euclidean symmetry filters.
   - Sharp cyclic witness bound $2 \le d \le 6$ in the indefinite and nonproportional definite regimes, complete nine-family global quadratic classification (including the ninth family **S**, sphere plus off-centre cylinder) with automatic global descent, and explicit separation of $m_{\mathrm{loc}} \equiv 1$ from $m_{\mathrm{glob}} = 2$.
3. **Rank-2 Helmholtz eigenfunction triples (Question 9.3, Theorem 1.3):** Exhaustive five-class partition of real rank-2 triples $(\Phi_1,\Phi_2,\Phi_3)$ with distinct eigenvalues on a ball ($m \le 3$ for nonconstant modes), global descriptions for Classes 1 to 3, rational Frobenius jet closures on $89/85/84/83$ coordinates for $m = 2$, finite line constructions at orders $12$ ($r \in \{0,2\}$) and $(4,6)$ ($r = 0$) for $m = 3$, explicit constant-$\ell$ families including the irreducible cubic $c = 2ab - \frac{4}{3}a^3$, and verified witnesses across all five classes and ranks $m \in \{1,2,3,4\}$.
4. **All spanning heat flows on a ball (Question 9.1, Theorem 1.4):** Global real-analytic label surface $M_H = B/H$ and its planar embedding criterion, generic rank classification $M_{\mathrm{gen}} \in \{1,2,3,4\}$ including the weighted-cone counterexample $u = HF(s,t) + c$ correcting Zaremba's $m = 3$ list and the global affine theorem for $M_{\mathrm{gen}} = 4$, an exact Hilbert-space linear parametrization $V(q) = \bigcup_{\mathrm{w}} \mathcal{T}_{\mathrm{w}}(\mathcal{H}_{\mathrm{w}})$ via coisometries, two global-only obstructions, and fixed-system spanning criteria on $P(TM_q)$.

## Reproducing the Independent Verifications

### 1. Stock Lean 4.33.1 Formalization (`lean/`)

The ten modules in `lean/src/` (`Heat.Sweep`, `Heat.Sextic`, `Heat.Ordinary`, `Heat.Gram`, `Heat.Chord`, `Heat.Iterates`, `Heat.Obstructions`, `Heat.Jets`, `Heat.Fibre`, and `Referee`) verify `Referee.sextics`, `Referee.quartic`, `Referee.rows`, and supporting lemmas using unmodified stock Lean `4.33.1` (commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`, relying only on the standard axioms `propext`, `Classical.choice`, and `Quot.sound`.

First verify the exact source digests:

```bash
(cd lean/src && shasum -a 256 -c ../sources.sha256)
```

With Lean `4.33.1` on `PATH` and `LEAN_PATH` containing a placeholder directory followed by the prebuilt Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` `.lake/build/lib/lean` package directories, rebuild all ten modules from scratch in an empty directory, audit axioms, and run `leanchecker -v` and `leanchecker -v --fresh Referee`:

```bash
python3 lean/verify.py
```

### 2. Python Symbolic and Interval-Arithmetic Checks (`code/`)

All 10 exact rational/SymPy scripts (`code/*.py`) and all 41 standalone symbolic and outward-rounded interval-arithmetic checks (`code/checks/check_*.py`) can be re-executed in both normal and `-O` modes using Python 3 with `sympy` and `mpmath`:

```bash
python3 -B code/replay_all.py
```

Total runtime is approximately 90 seconds on Apple silicon, checking SHA-256 digests and passing all assertions in both normal and `-O` modes with exit code 0.

### 3. Rebuilding the Figures and Manuscript (`paper/`)

To regenerate the vector figures (`paper/fibres.pdf` and `paper/cone.pdf`, requires `reportlab`) and compile the manuscript (`paper/heat1861.pdf`, zero warnings with Tectonic):

```bash
python3 paper/figures.py
(cd paper && tectonic -X compile heat1861.tex)
```

## Verification Scope

The ten-module Lean `4.33.1` formalization in `lean/` formally verifies Question 9.4 (`Referee.sextics` and `Referee.quartic`), the Gram criterion (`Referee.rows`), and supporting moment, chord, iterate, and obstruction lemmas with standard axioms only. The analytic, geometric, global surface, finite-chain, Frobenius closure, and fixed-system theorems for Questions 9.1, 9.2, and 9.3 are proved in full in `paper/heat1861.pdf`, accompanied by the 51 Python/SymPy/mpmath verification scripts in `code/` re-checking algebraic identities, differential operators, rank bounds, normal forms, and all explicit witnesses.

## Acknowledgements and Use of Automated Tools

The author directed the investigation, formalization, and verification and takes full responsibility for the mathematical content. Large language models and symbolic computation tools were used to assist with exploring proof strategies, checking algebraic identities and examples, and preparing the Lean 4 formalization. The unmodified Lean 4.33.1 kernel and `leanchecker` independently verified the formal proofs in `lean/`, and all supplementary symbolic and interval checks in `code/` were independently replayed from source.

## License

Dual license: CC-BY-4.0 for the manuscript, figures, and explanatory prose; MIT (see [LICENSE-CODE.txt](LICENSE-CODE.txt)) for the Lean 4 formalization, Python verification scripts, and figure generator.
