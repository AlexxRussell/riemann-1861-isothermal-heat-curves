# Isothermal heat curves and Riemann's 1861 questions

Alexander J. D. Russell · [ORCID](https://orcid.org/0009-0005-1759-4460) · [Paper and archive (v2.0.0)](https://doi.org/10.5281/zenodo.25781750)

This Lean 4.37.1 formalization verifies the principal theorems addressing all four parts of [Question 9 of *Forgotten open questions II*](https://github.com/KokunoYumeto/forgotten-open-questions/blob/567cdc41d105e38dda0eb9f6fa9c0b3f4c2dedcf/volume2/forgotten_open_questions_II.pdf), originating in [Riemann's 1861 Paris heat memoir](https://doi.org/10.1017/CBO9781139568050.023).

## What the ten theorems say

[Challenge.lean](Challenge.lean) states all ten target theorems directly over Mathlib with no custom inductive or structure types. Derivatives, Laplacians, Gram matrices, fibre components, heat flows, and Killing motions are written in ordinary Euclidean coordinates on $\mathbb{R}^3$.

* **`RiemannHeat.sextics`** (Question 9.4, Theorem 1.1) proves that a real homogeneous sextic $v$ has everywhere linearly dependent gradients $(\nabla v, \nabla\Delta v, \nabla\Delta^2 v)$ if and only if, up to an orthogonal change of coordinates and real scaling, it belongs to one of six explicit normal-form families.
* **`RiemannHeat.quartic`** (Question 9.4, Theorem 1.2) proves that outside two explicit degenerate classes of homogeneous quartics ($\Delta g = 0$ or $g = c(\Delta g)^2$), every admissible sextic with Laplacian $g$ is uniquely determined by its value and one explicit normal derivative at a single point.
* **`RiemannHeat.rows`** (Question 9.1, Theorem 1.3) proves the exact Hilbert-space Gram criterion equating a quadratic-form bound on all finitely supported linear combinations with the existence of a bounded-norm realizing vector.
* **`RiemannHeat.weighted_classification`** (Question 9.1, Theorem 1.4) classifies all spanning classical heat flows basic on connected arcs of the weighted harmonic cone $(H, Q)$ on any Euclidean ball in the upper half-space $y > 0$: they are precisely $H(x) F(t, s(x)) + c$, where $F$ solves $F_t = 2 F_{zz}$ and its first spatial jet $(F, F_z)$ spans $\mathbb{R}^2$ across time at every $z \in s(B)$.
* **`RiemannHeat.weighted_cone`** (Question 9.1, Theorem 1.4) constructs an explicit four-mode real-analytic heat flow on every upper half-space ball with arc and global rank $3$ that spans everywhere and lies outside both Zaremba alternatives (parallel envelopes and three-product sums with a stationary term).
* **`RiemannHeat.weighted_gaussian`** (Question 9.1, Theorem 1.4) proves that the weighted Gaussian pulse spans on $y > 0$ precisely where $s(x) \ne 0$, and gives an explicit rank-$3$ counterexample on the ball of radius $1/2$ around $(0, 1, 0)$.
* **`RiemannHeat.rank_four_extremal`** (Question 9.1) exhibits an explicit spanning heat flow whose fibres attain the maximum Gram affine rank $4$ everywhere on any nonempty open set.
* **`RiemannHeat.separation_local_global`** (Question 9.2) exhibits a spanning heat flow on a Euclidean ball whose connected fibre arcs have rank $1$ everywhere while complete fibres jump to global rank $2$ at the origin.
* **`RiemannHeat.global_obstruction`** (Question 9.2) constructs a real-analytic regular covering-space pair of arc rank $2$ supporting a spanning arc-basic classical heat flow, while proving that every classical heat flow constant on complete fibres is stationary affine in one harmonic coordinate and never spans.
* **`RiemannHeat.helmholtz_classification`** (Question 9.3, Theorem 1.5) proves that every distinct-eigenvalue Helmholtz triple with pointwise gradient span of dimension $2$ on a nonempty connected open domain is real-analytic, preserves regularity along connected fibre arcs, has a unique intrinsic open-dense arc rank $r \in \{1, 2, 3, 4\}$ (with $r \le 3$ when all three modes vary), partitions into five mutually exclusive classes, and has $r = 1$ if and only if it admits a nonzero (equivalently everywhere nonvanishing) Euclidean Killing symmetry.

## Structure of the library

All 2,761 `.lean` files use Lean 4.37.1 `module` mode. [Solution.lean](Solution.lean) imports [Referee.lean](Referee.lean) (which imports [Flows.lean](Flows.lean) and the complete `Heat/` development) and proves all ten theorems with `#print axioms` checks. Every proof module in the repository is reachable from [Solution.lean](Solution.lean); no proof imports [Challenge.lean](Challenge.lean).

## Verification

With Elan, Git, and Linux bubblewrap, run the following commands from a fresh checkout:

```sh
lake exe cache get
lake build
lake comparator --config comparator.json
```

The ten deliberate placeholders in [Challenge.lean](Challenge.lean) define the verification contract for Comparator. [comparator.json](comparator.json) permits only `propext`, `Classical.choice`, and `Quot.sound`. The [preflight workflow](.github/workflows/palomar.yml) runs Palomar's pinned submission pipeline on this branch.

See [formalization.yaml](formalization.yaml) for sources, automated assistance, scope, and review notes. This branch is licensed under [MIT](LICENSE); the archived manuscript retains its CC-BY-4.0 licence.
