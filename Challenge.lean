module

public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Mathlib.Topology.Connected.Basic

@[expose] public section

/-!
# Isothermal heat curves and Riemann's 1861 questions

Self-contained Mathlib statements for the principal theorems addressing all four
parts of Question 9 from *Forgotten open questions II* (Riemann 1861): homogeneous
sextic classification and quartic interpolation (9.4), the Hilbert-space Gram row test,
weighted-cone counterexamples and rank-four extremal heat flows (9.1), local versus
global fibre-rank separation and global obstructions (9.2), and the intrinsic
five-class and Killing-symmetry classification of distinct-eigenvalue Helmholtz
triples (9.3).
-/

noncomputable section
namespace RiemannHeat
open MvPolynomial Matrix Real Set
open scoped RealInnerProductSpace

abbrev R3 := Fin 3 → ℝ
abbrev Poly := MvPolynomial (Fin 3) ℝ
abbrev Mat (K : Type) := Matrix (Fin 3) (Fin 3) K

/-- Ordinary coordinate partial derivative, gradient and Laplacian on R3. -/
def partialAt (i : Fin 3) (f : R3 → ℝ) (x : R3) : ℝ :=
  deriv (fun t => f (Function.update x i t)) (x i)

def D (f : R3 → ℝ) (x : R3) (i : Fin 3) : ℝ := partialAt i f x

def L (f : R3 → ℝ) (x : R3) : ℝ :=
  partialAt 0 (partialAt 0 f) x + partialAt 1 (partialAt 1 f) x +
    partialAt 2 (partialAt 2 f) x

/-- Polynomial normal-form building blocks for real homogeneous sextics. -/
def Sym {K : Type} [CommRing K] (A : Mat K) : Prop := ∀ i j, A i j = A j i
def Orth {K : Type} [CommRing K] (A : Mat K) : Prop := A * Aᵀ = 1
def Proj {K : Type} [CommRing K] (A : Mat K) : Prop := Sym A ∧ A * A = A

def lin {K : Type} [CommRing K] (A : Mat K) (i : Fin 3) : MvPolynomial (Fin 3) K :=
  ∑ j, C (A i j) * X j

def quadForm {K : Type} [CommRing K] (A : Mat K) : MvPolynomial (Fin 3) K :=
  ∑ i, X i * lin A i

def rotate {K : Type} [CommRing K] (A : Mat K) :
    MvPolynomial (Fin 3) K →ₐ[K] MvPolynomial (Fin 3) K :=
  MvPolynomial.aeval (lin A)

def polyLap {K : Type} [CommRing K] (p : MvPolynomial (Fin 3) K) : MvPolynomial (Fin 3) K :=
  pderiv 0 (pderiv 0 p) + pderiv 1 (pderiv 1 p) + pderiv 2 (pderiv 2 p)

def polyX : Poly := X 0
def polyY : Poly := X 1
def polyZ : Poly := X 2
def polyRho : Poly := polyX ^ 2 + polyY ^ 2
def polyR : Poly := polyRho + polyZ ^ 2
def polyQ5 : Poly := polyRho + 2 * polyZ ^ 2

def Solid (n : ℕ) (f : Poly) : Prop := f.IsHomogeneous n ∧ polyLap f = 0
def Planar (n : ℕ) (f : Poly) : Prop := Solid n f ∧ pderiv 2 f = 0

def fifth (a : ℝ) (H : Poly) : Poly := polyQ5 * (C a * (3 * polyRho ^ 2 + 2 * polyQ5 ^ 2) + H)

def q6 (t j : ℝ) : Poly := C (1 + t) * polyX ^ 2 + C (1 - t) * polyY ^ 2 + C j * polyZ ^ 2

def tail6 (t k : ℝ) : Poly := C (12 * (1 - t ^ 2)) * (polyX ^ 2 * polyY ^ 2) + C k * polyZ ^ 4

def sixth (t j : ℝ) : Poly :=
  q6 t j * (q6 t j ^ 2 + tail6 t (if j = 1 then 2 else 0))

def realPart (v : Poly) (p : MvPolynomial (Fin 3) ℂ) : Prop :=
  MvPolynomial.map Complex.ofRealHom v =
    C (1 / 2 : ℂ) * (p + MvPolynomial.map (starRingEnd ℂ) p)

def onto (u : Fin 3 → ℂ) : Mat ℂ := Matrix.of fun i j => u i * u j / (u ⬝ᵥ u)

def First (v : Poly) : Prop :=
  (∃ k h : Poly, Solid 6 k ∧ Solid 4 h ∧ v = k + polyR * h) ∨
  (v.IsHomogeneous 6 ∧ pderiv 2 v = 0) ∨
  (∃ (M : Mat ℝ) (a : ℝ) (k : Poly), Proj M ∧ M ≠ 0 ∧ Solid 6 k ∧ v = k + C a * quadForm M ^ 3) ∨
  ∃ a b c d : ℝ,
    v = C a * polyRho ^ 3 + C b * (polyRho ^ 2 * polyZ ^ 2) +
      C c * ((polyZ ^ 2) ^ 2 * polyRho) + C d * (polyZ ^ 2) ^ 3

def Second (v : Poly) : Prop :=
  (∃ (M N : Mat ℝ) (a b : ℝ), Proj M ∧ Proj N ∧
    v = C a * quadForm M ^ 3 + C b * quadForm N ^ 3) ∨
  ∃ (u : Fin 3 → ℂ) (γ : ℂ) (M : Mat ℂ), u ⬝ᵥ u ≠ 0 ∧
    (M = onto u ∨ M = 1 - onto u) ∧ realPart v (C γ * quadForm M ^ 3)

def Third (v : Poly) : Prop :=
  ∃ (M N : Mat ℝ) (a δ : ℝ), Proj M ∧ Sym N ∧
    (δ = 1 ∨ δ = 0 ∨ δ = 1 / 2) ∧ M * N + N * M = (2 * δ) • N ∧
    v = quadForm M ^ 2 * (C a * quadForm M + quadForm N)

def Fourth (v : Poly) : Prop :=
  ∃ (ν : Fin 3 → ℝ) (u w : Fin 3 → ℂ) (a b c d γ : ℂ),
    ν ≠ 0 ∧ (∑ i, (ν i : ℂ) * u i = 0) ∧ (∑ i, (ν i : ℂ) * w i = 0) ∧
    (∑ i, (ν i : ℂ) * u i ^ 2 = 0) ∧ (∑ i, (ν i : ℂ) * w i ^ 2 = 0) ∧
    (∑ i, (ν i : ℂ) * u i * w i ≠ 0) ∧
    (((∀ i, starRingEnd ℂ (u i) = u i) ∧ (∀ i, starRingEnd ℂ (w i) = w i)) ∨
      (∀ i, starRingEnd ℂ (u i) = w i)) ∧
    diagonal u * diagonal u = a • diagonal u + b • diagonal w ∧
    diagonal w * diagonal w = c • diagonal u + d • diagonal w ∧
    realPart v (C γ * (C c * quadForm (diagonal u) ^ 3 - C b * quadForm (diagonal w) ^ 3))

def Fifth (v : Poly) : Prop :=
  (∃ (a : ℝ) (k : Poly), Solid 4 k ∧ v = polyR * (C a * polyR ^ 2 + k)) ∨
  (∃ (a : ℝ) (h : Poly), Planar 4 h ∧ v = polyZ ^ 2 * (C a * polyZ ^ 4 + h)) ∨
  (∃ (a : ℝ) (h : Poly), Planar 3 h ∧ v = polyZ ^ 3 * (C a * polyZ ^ 3 + h)) ∨
  (∃ (a : ℝ) (h : Poly), Planar 3 h ∧ v = polyRho * (C a * polyRho ^ 2 + polyZ * h)) ∨
  ∃ (a : ℝ) (h : Poly), Planar 4 h ∧ v = fifth a h

def Sixth (v : Poly) : Prop :=
  ∃ t j : ℝ, (j = 1 ∨ j = 2) ∧ v = sixth t j

def SixFamilies (v : Poly) : Prop :=
  ∃ (A : Mat ℝ) (c : ℝ) (w : Poly), Orth A ∧
    (First w ∨ Second w ∨ Third w ∨ Fourth w ∨ Fifth w ∨ Sixth w) ∧
    v = C c * rotate A w

def inFibre (p v : Poly) : Prop :=
  v.IsHomogeneous 6 ∧ L (fun y => eval y v) = (fun y => eval y p) ∧
    ∀ x : R3, let f := fun y => eval y v
      ¬LinearIndependent ℝ ![D f x, D (L f) x, D (L (L f)) x]

/-- Fibre geometry, Gram affine ranks, heat flows and Helmholtz modes on R3. -/
def ball (p : R3) (r : ℝ) : Set R3 :=
  {_q : R3 | 0 < r} ∩ {q : R3 | (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 + (q 2 - p 2) ^ 2 < r ^ 2}

def gram (a b : R3 → ℝ) (x : R3) : R3 :=
  ![D a x ⬝ᵥ D a x, D a x ⬝ᵥ D b x, D b x ⬝ᵥ D b x]

def regular (a b : R3 → ℝ) (x : R3) : Prop := D a x ⨯₃ D b x ≠ 0

def fibre (a b : R3 → ℝ) (B : Set R3) (x : R3) : Set R3 :=
  {y | y ∈ B ∧ a y = a x ∧ b y = b x}

def rankOn (a b : R3 → ℝ) (S : Set R3) : ℕ :=
  1 + Module.finrank ℝ (vectorSpan ℝ (gram a b '' S))

def globalRank (a b : R3 → ℝ) (B : Set R3) (x : R3) : ℕ := rankOn a b (fibre a b B x)

def arcRank (a b : R3 → ℝ) (B : Set R3) (x : R3) : ℕ :=
  rankOn a b (connectedComponentIn (fibre a b B x) x)

def basicOnArcs (a b : R3 → ℝ) (B : Set R3) (g : R3 → ℝ) : Prop :=
  ∀ p ∈ B, ∀ x ∈ connectedComponentIn (fibre a b B p) p,
    ∀ y ∈ connectedComponentIn (fibre a b B p) p, g x = g y

def basicOnFibres (a b : R3 → ℝ) (B : Set R3) (g : R3 → ℝ) : Prop :=
  ∀ x ∈ B, ∀ y ∈ B, a x = a y → b x = b y → g x = g y

def Caloric (u : ℝ → R3 → ℝ) : Prop :=
  (∀ t, ContDiff ℝ 2 (u t)) ∧ ∀ t x, HasDerivAt (fun τ => u τ x) (L (u t) x) t

def CaloricOn (B : Set R3) (I : Set ℝ) (u : ℝ → R3 → ℝ) : Prop :=
  ∀ t ∈ I, ∀ x ∈ B, ContDiffAt ℝ 2 (u t) x ∧ HasDerivAt (fun τ => u τ x) (L (u t) x) t

def ClassicalOn (B : Set R3) (I : Set ℝ) (u : ℝ → R3 → ℝ) : Prop :=
  CaloricOn B I u ∧
  (∀ t ∈ I, ∀ y ∈ B, ContinuousAt (Function.uncurry u) (t, y)) ∧
  (∀ t ∈ I, ∀ y ∈ B, ∀ i : Fin 3,
    ContinuousAt (fun z : ℝ × R3 => partialAt i (u z.1) z.2) (t, y)) ∧
  (∀ t ∈ I, ∀ y ∈ B, ContinuousAt (fun z : ℝ × R3 => L (u z.1) z.2) (t, y))

def Spanning (u : ℝ → R3 → ℝ) (I : Set ℝ) (x : R3) : Prop :=
  Module.finrank ℝ (Submodule.span ℝ ((fun t => D (u t) x) '' I)) = 2

/-- Weighted harmonic cone on y > 0 and Zaremba's two candidate flow families. -/
def upper : Set R3 := {p | 0 < p 1}
def rCyl (p : R3) : ℝ := √(p 0 ^ 2 + p 1 ^ 2)
def H (p : R3) : ℝ := √(rCyl p + p 0) / rCyl p
def sCoord (p : R3) : ℝ := rCyl p + p 2
def Q (p : R3) : ℝ := H p * sCoord p

def OneDim (F : ℝ → ℝ → ℝ) (J I : Set ℝ) : Prop :=
  (∀ t ∈ I, ∀ z ∈ J, ContDiffAt ℝ 2 (F t) z) ∧
  ∀ t ∈ I, ∀ z ∈ J, HasDerivAt (fun τ => F τ z) (2 * deriv (deriv (F t)) z) t

def JetSpans (F : ℝ → ℝ → ℝ) (I : Set ℝ) (z : ℝ) : Prop :=
  ∃ t ∈ I, ∃ u ∈ I, F t z * deriv (F u) z - deriv (F t) z * F u z ≠ 0

def signal4 (t : ℝ) (x : R3) : ℝ :=
  H x * ∑ i : Fin 4, exp (((i.val : ℝ) + 1) * sCoord x) * exp (2 * ((i.val : ℝ) + 1) ^ 2 * t)

def pulse (t : ℝ) (x : R3) : ℝ :=
  H x * (exp (-(sCoord x ^ 2) / (8 * t)) / √t)

def ParallelEnvelope (u : ℝ → R3 → ℝ) (B : Set R3) (I : Set ℝ) : Prop :=
  ∃ (α β : R3 → ℝ) (μ : ℝ) (g : ℝ → ℝ → ℝ), ContinuousOn β B ∧
    ∀ t ∈ I, ∀ x ∈ B, u t x = α x * exp (μ * t) + g t (β x)

def ThreeProducts (u : ℝ → R3 → ℝ) (B : Set R3) (I : Set ℝ) : Prop :=
  ∃ (v : R3 → ℝ) (f : Fin 3 → R3 → ℝ) (g : Fin 3 → ℝ → ℝ),
    ∀ t ∈ I, ∀ x ∈ B, u t x = v x + ∑ i, g i t * f i x

/-- Helmholtz eigenfunctions, open-dense properties and Euclidean Killing motions. -/
def EigenOn (B : Set R3) (f : R3 → ℝ) (μ : ℝ) : Prop :=
  ContDiffOn ℝ 2 f B ∧ ∀ x ∈ B, L f x = μ * f x

def Generic (B : Set R3) (P : R3 → Prop) : Prop :=
  ∃ U : Set R3, IsOpen U ∧ U ⊆ B ∧ B ⊆ closure U ∧ ∀ x ∈ U, P x

def Active (B : Set R3) (a b : R3 → ℝ) : Prop := ∃ x ∈ B, regular a b x
def Constant (B : Set R3) (f : R3 → ℝ) : Prop := ∃ k : ℝ, ∀ x ∈ B, f x = k
def Varying (B : Set R3) (a b c : R3 → ℝ) : Prop :=
  ¬Constant B a ∧ ¬Constant B b ∧ ¬Constant B c

def motion (d w x : R3) : R3 := d + (w ⨯₃ x)
def Kills (B : Set R3) (d w : R3) (f : R3 → ℝ) : Prop :=
  ∀ x ∈ B, motion d w x ⬝ᵥ D f x = 0

/-- Question 9.4, Theorem 1.1. A real homogeneous sextic has everywhere
linearly dependent iterated-Laplacian gradients iff, in some orthonormal
coordinates and up to a real scalar multiple, it belongs to one of six
explicit normal-form families. -/
theorem sextics (v : Poly) :
    (v.IsHomogeneous 6 ∧ ∀ x : R3,
      let f := fun y => eval y v
      ¬LinearIndependent ℝ ![D f x, D (L f) x, D (L (L f)) x]) ↔
    SixFamilies v := by
  sorry

/-- Question 9.4, Theorem 1.2. Apart from two explicit degenerate classes of
homogeneous quartics, every admissible sextic over a quartic p is uniquely
determined by two scalar measurements at a single point. -/
theorem quartic (p : Poly) (hp : p.IsHomogeneous 4) :
    let g := fun y => eval y p
    ((L g = 0 ∨ ∃ c : ℝ, ∀ x, g x = c * L g x ^ 2) ∧
      ∀ v : Poly, v.IsHomogeneous 6 → L (fun y => eval y v) = g → inFibre p v) ∨
    (∃ a : R3, let n := a ⨯₃ (D g a ⨯₃ D (L g) a)
      n ≠ 0 ∧ ∀ v w, inFibre p v → inFibre p w →
        eval a v = eval a w →
        n ⬝ᵥ D (fun y => eval y v) a = n ⬝ᵥ D (fun y => eval y w) a → v = w) := by
  sorry

/-- Question 9.1, Theorem 1.3. Exact Hilbert-space Gram criterion for
simultaneous realization of linear functionals with norm bound M. -/
theorem rows {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (r : I → E) (b : I → ℝ) (M : ℝ) (hM : 0 ≤ M) :
    (∀ c : I →₀ ℝ,
      (Finsupp.linearCombination ℝ b c) ^ 2 ≤
        M ^ 2 * ⟪Finsupp.linearCombination ℝ r c, Finsupp.linearCombination ℝ r c⟫) ↔
    (∃ u : E, ‖u‖ ≤ M ∧ ∀ i, ⟪u, r i⟫ = b i) := by
  sorry

/-- Question 9.1, Theorem 1.4 (classification). On every upper half-space ball,
a spanning classical heat flow basic on arcs of the weighted harmonic cone (H, Q)
is precisely H(x) F(t, s(x)) + c where F solves F_t = 2 F_zz and its first spatial
jet spans R2 everywhere on s(B). -/
theorem weighted_classification {p : R3} {R : ℝ} {I : Set ℝ} {u : ℝ → R3 → ℝ}
    (hr : 0 < R) (hp : R ≤ p 1) (hi : IsOpen I) (hc : IsPreconnected I) (hn : I.Nonempty) :
    ((CaloricOn (ball p R) I u ∧ ∀ t ∈ I, basicOnArcs H Q (ball p R) (u t)) ∧
      ∀ x ∈ ball p R, Spanning u I x) ↔
    ∃ (c : ℝ) (F : ℝ → ℝ → ℝ), OneDim F (sCoord '' ball p R) I ∧
      (∀ t ∈ I, ∀ x ∈ ball p R, u t x = H x * F t (sCoord x) + c) ∧
      ∀ z ∈ sCoord '' ball p R, JetSpans F I z := by
  sorry

/-- Question 9.1, Theorem 1.4 (four-mode witness). On every upper half-space
ball, four positive exponential modes produce an everywhere-spanning analytic
heat flow of arc and global rank 3 outside both Zaremba alternatives. -/
theorem weighted_cone {p : R3} {R : ℝ} {I : Set ℝ}
    (hr : 0 < R) (hp : R ≤ p 1) (hi : IsOpen I) (hn : I.Nonempty) :
    let B := ball p R
    (∀ x ∈ B, regular H Q x ∧ L H x = 0 ∧ L Q x = 0 ∧
      arcRank H Q B x = 3 ∧ globalRank H Q B x = 3) ∧
    AnalyticOnNhd ℝ (fun z : ℝ × R3 => signal4 z.1 z.2) (I ×ˢ B) ∧
    CaloricOn B I signal4 ∧
    (∀ t ∈ I, basicOnArcs H Q B (signal4 t)) ∧
    (∀ x ∈ B, Spanning signal4 I x) ∧
    ¬ParallelEnvelope signal4 B I ∧ ¬ThreeProducts signal4 B I := by
  sorry

/-- Question 9.1, Theorem 1.4 (Gaussian pulse). On the upper half-space the
Gaussian pulse spans precisely where s(x) != 0, and on the ball of radius 1/2
about (0, 1, 0) it gives a rank-3 counterexample to both Zaremba alternatives. -/
theorem weighted_gaussian {I : Set ℝ} (hi : IsOpen I) (hn : I.Nonempty)
    (ht : I ⊆ Ioi (0 : ℝ)) :
    let B := ball ![0, 1, 0] (1 / 2)
    (∀ x ∈ upper, Spanning pulse I x ↔ sCoord x ≠ 0) ∧
    (∀ x ∈ B, regular H Q x ∧ arcRank H Q B x = 3 ∧ globalRank H Q B x = 3) ∧
    (CaloricOn B I pulse ∧ ∀ t ∈ I, basicOnArcs H Q B (pulse t)) ∧
    (∀ x ∈ B, Spanning pulse I x) ∧
    ¬ParallelEnvelope pulse B I ∧ ¬ThreeProducts pulse B I := by
  sorry

/-- Question 9.1 (extremal rank 4). Explicit spanning heat flow whose fibres
attain the maximum possible Gram affine rank 4 everywhere on any open set. -/
theorem rank_four_extremal (B : Set R3) (ho : IsOpen B) (hn : B.Nonempty) :
    let alpha : R3 → ℝ := fun p => exp (p 0) + exp (p 1)
    let beta : R3 → ℝ := fun p => exp (√2 * p 0) + exp (√2 * p 2)
    let temp : ℝ → R3 → ℝ := fun t p => exp t * alpha p + exp (2 * t) * beta p
    Caloric temp ∧
    (∀ I : Set ℝ, IsOpen I → I.Nonempty → ∀ x ∈ B, Spanning temp I x) ∧
    (∀ x ∈ B, regular alpha beta x ∧ arcRank alpha beta B x = 4 ∧
      globalRank alpha beta B x = 4) ∧
    IsGreatest (arcRank alpha beta B '' B) 4 := by
  sorry

/-- Question 9.2 (local versus global rank separation). Explicit spanning heat
flow on a Euclidean ball whose connected fibre arcs have rank 1 everywhere,
while complete fibres jump to global rank 2 at the origin. -/
theorem separation_local_global :
    let D := ball ![0, π, 0] 4
    let a : R3 → ℝ := fun p => exp (p 0) * cos (p 1)
    let b : R3 → ℝ := fun p =>
      exp (2 * p 0) * sin (p 1) + (1 / 100 : ℝ) * exp ((√13 / 2) * p 0) * sin (p 1 / 2)
    let u : ℝ → R3 → ℝ := fun t p => a p + exp (3 * t) * b p
    let p₀ : R3 := ![0, 0, 0]
    let p₂ : R3 := ![0, π, 0]
    Caloric u ∧ (∀ I : Set ℝ, IsOpen I → I.Nonempty → ∀ x ∈ D, Spanning u I x) ∧
    (∀ x ∈ D, regular a b x ∧ arcRank a b D x = 1) ∧
    p₀ ∈ D ∧ p₂ ∈ D ∧ globalRank a b D p₀ = 2 ∧ globalRank a b D p₂ = 1 := by
  sorry

/-- Question 9.2 (global fibre obstruction). Explicit real-analytic regular
pair of arc rank 2 supporting a spanning classical heat flow basic on arcs,
whereas every classical heat flow constant on complete fibres is stationary
affine in a single harmonic coordinate and never spans. -/
theorem global_obstruction :
    let p : R3 → ℝ := fun x => exp (x 0) * cos (x 1)
    let ang : ℝ → ℝ := fun z => z + sin (z / 2) / 2
    let a : R3 → ℝ := fun x => exp (p x) * cos (ang (x 2))
    let b : R3 → ℝ := fun x => exp (p x) * sin (ang (x 2))
    let dom := ball ![0, 0, π] 5
    let w : ℝ → R3 → ℝ := fun t x => p x + exp (-t) * sin (x 2) + exp (-4 * t) * sin (2 * x 2)
    (∀ x, AnalyticAt ℝ a x ∧ AnalyticAt ℝ b x ∧ regular a b x) ∧
    (∀ x ∈ dom, arcRank a b dom x = 2) ∧
    (∀ I, IsOpen I → ClassicalOn dom I w) ∧ (∀ t, basicOnArcs a b dom (w t)) ∧
    (∀ I : Set ℝ, IsOpen I → I.Nonempty → ∀ x ∈ dom, Spanning w I x) ∧
    ∀ (I : Set ℝ) (u : ℝ → R3 → ℝ), IsOpen I → IsPreconnected I → I.Nonempty →
      ClassicalOn dom I u → (∀ t ∈ I, basicOnFibres a b dom (u t)) →
      (∃ d c : ℝ, ∀ t ∈ I, ∀ x ∈ dom, u t x = d * p x + c) ∧
        ∀ x ∈ dom, ¬Spanning u I x := by
  sorry

/-- Question 9.3, Theorem 1.5. On any nonempty connected open domain, every
distinct-eigenvalue Helmholtz triple with pointwise gradient span of dimension 2
is real-analytic, admits a unique intrinsic open-dense arc rank r in {1, 2, 3, 4}
(with r <= 3 when all three modes vary), partitions into five mutually exclusive
classes, and has r = 1 iff it admits a nonzero (equivalently nonvanishing)
Euclidean Killing symmetry. -/
theorem helmholtz_classification {B : Set R3} {a b c : R3 → ℝ} {μ₁ μ₂ μ₃ : ℝ}
    (ho : IsOpen B) (hc : IsPreconnected B) (hn : B.Nonempty)
    (hd : μ₁ ≠ μ₂ ∧ μ₁ ≠ μ₃ ∧ μ₂ ≠ μ₃)
    (ha : EigenOn B a μ₁) (hb : EigenOn B b μ₂) (hce : EigenOn B c μ₃)
    (hrank : ∀ x ∈ B, Module.finrank ℝ (Submodule.span ℝ {D a x, D b x, D c x}) = 2) :
    AnalyticOnNhd ℝ a B ∧ AnalyticOnNhd ℝ b B ∧ AnalyticOnNhd ℝ c B ∧
    ∃! r : ℕ, 1 ≤ r ∧ r ≤ 4 ∧
      (∀ x ∈ B, regular a b x →
        (∀ y ∈ connectedComponentIn (fibre a b B x) x, regular a b y ∧ c y = c x) ∧
        arcRank a b B x ≤ r) ∧
      Generic B (fun x =>
        (regular a b x ∨ regular b c x ∨ regular c a x) ∧
        (Active B a b → regular a b x ∧ arcRank a b B x = r) ∧
        (Active B b c → regular b c x ∧ arcRank b c B x = r) ∧
        (Active B c a → regular c a x ∧ arcRank c a B x = r)) ∧
      ((Constant B a ∨ Constant B b ∨ Constant B c) ∨
        (Varying B a b c ∧ ¬(Active B a b ∧ Active B b c ∧ Active B c a)) ∨
        (Varying B a b c ∧ Active B a b ∧ Active B b c ∧ Active B c a ∧
          (r = 1 ∨ r = 2 ∨ r = 3))) ∧
      (Varying B a b c → r ≤ 3) ∧
      (Constant B c → (∃ k : ℝ, (∀ x ∈ B, c x = k) ∧ μ₃ * k = 0) ∧
        ∀ x ∈ B, regular a b x) ∧
      ((∃ d w : R3, (d ≠ 0 ∨ w ≠ 0) ∧ Kills B d w a ∧ Kills B d w b ∧ Kills B d w c) ↔
        r = 1) ∧
      ((∃ d w : R3, (∀ x ∈ B, motion d w x ≠ 0) ∧
        Kills B d w a ∧ Kills B d w b ∧ Kills B d w c) ↔ r = 1) := by
  sorry

end RiemannHeat
