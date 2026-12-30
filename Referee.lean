module

public import Heat.Ordinary
public import Heat.Gram
public import Heat.Chord
public import Heat.Iterates
public import Heat.Obstructions
public import Heat.Fibre
public import Heat.Pencil.Classification
public import Heat.Weighted.GaussianExample
public import Flows
public import Heat.Helmholtz.Inhabited
public import Heat.Helmholtz.FourierBessel
public import Heat.Helmholtz.TripleExtension
public import Heat.Helmholtz.Product
public import Heat.Helmholtz.CubicFamily
public import Heat.Helmholtz.RankTwoAtlas
public import Heat.Helmholtz.UniqueCompletion
public import Heat.Helmholtz.SharpFour
public import Heat.Helmholtz.ConeSharp
public import Heat.Helmholtz.EnvelopeAtlas
public import Heat.Helmholtz.NullUnique
public import Heat.Helmholtz.NullCubicLine
public import Heat.Helmholtz.SymbolDetect
public import Heat.Helmholtz.LineTwelve
public import Heat.Helmholtz.ConicResidual
public import Heat.Helmholtz.HessianClass
public import Heat.Helmholtz.WaveGlobal
public import Heat.Helmholtz.RecoveryGlobal
public import Heat.Helmholtz.SingularExplicit
public import Heat.Helmholtz.RootsAtlas
public import Heat.Helmholtz.EllipticFinite
public import Heat.Helmholtz.EikonalClass
public import Heat.Helmholtz.ShapeTheorem
public import Heat.Helmholtz.RationalField
public import Heat.Helmholtz.RationalClass
public import Heat.Helmholtz.RealizeAtlas
public import Heat.Helmholtz.RealizeLocal
public import Heat.Helmholtz.RayCoverage
public import Heat.Helmholtz.RayRecover
public import Heat.Helmholtz.RayPairRealize
public import Heat.Helmholtz.RayFiniteInput
public import Heat.Helmholtz.DrivePair
public import Heat.Helmholtz.StiffRedundant
public import Heat.Helmholtz.FibreAll
public import Heat.Helmholtz.InputsGeneration
public import Heat.Helmholtz.BiWaveGlobal
public import Heat.Helmholtz.MixedWaveGlobal
public import Heat.Helmholtz.WideWaveGlobal
public import Heat.Helmholtz.GlobalDistance
public import Heat.Helmholtz.DistancePair
public import Heat.Helmholtz.ConstantGeneration
public import Heat.Helmholtz.ReducedGlobal
public import Heat.Helmholtz.ChainCenter
public import Heat.Helmholtz.ChainRank
public import Heat.Helmholtz.WitnessCylinderClass
public import Heat.Helmholtz.WitnessDriftRegular
public import Heat.Helmholtz.WitnessPowerThirdClass
public import Heat.Helmholtz.WitnessPowerFifthPeak
public import Heat.Helmholtz.WitnessConeClass
public import Heat.Helmholtz.WitnessTilted
public import Heat.Helmholtz.WitnessHelical
public import Heat.Helmholtz.WitnessClassOne
public import Heat.Helmholtz.WitnessDag
public import Heat.Helmholtz.SolidHarmonic
public import Heat.Global.RayReachLens
public import Heat.Global.ChainProlong
public import Heat.Global.RayReachComplex
public import Heat.Global.RayReachGlobal
public import Heat.Global.RayReachUnique
public import Heat.Global.IntegralNonvanish
public import Heat.Global.IntegralNonvanishC1
public import Heat.Global.RayReachUniform
public import Heat.Global.ComplexPotentials

@[expose] public section

/-! Literal binding of the principal polynomial and interpolation statements. -/

noncomputable section
namespace Referee
open scoped RealInnerProductSpace

abbrev R3 := Fin 3 → ℝ

def partialAt (i : Fin 3) (f : R3 → ℝ) (x : R3) :=
  deriv (fun t => f (Function.update x i t)) (x i)

def D (f : R3 → ℝ) (x : R3) (i : Fin 3) := partialAt i f x

def L (f : R3 → ℝ) (x : R3) :=
  partialAt 0 (partialAt 0 f) x + partialAt 1 (partialAt 1 f) x +
    partialAt 2 (partialAt 2 f) x

/-- Question 9.4, Theorem 1.1. In some orthonormal coordinates and up to a
real scalar multiple, the sextic is a member of one of the six families. -/
theorem sextics (v : MvPolynomial (Fin 3) ℝ) :
    (v.IsHomogeneous 6 ∧ ∀ x : R3,
      let f := fun y => MvPolynomial.eval y v
      ¬LinearIndependent ℝ ![D f x, D (L f) x, D (L (L f)) x]) ↔
    Heat.Normal.SixFamilies v := by
  have h := Heat.Normal.classification v
  rw [Heat.Normal.admissible_ordinary] at h
  exact h

/-- The independent linear-projector parametrization of the same locus. -/
theorem sextics_projector (v : MvPolynomial (Fin 3) ℝ) :
    (v.IsHomogeneous 6 ∧ ∀ x : R3,
      let f := fun y => MvPolynomial.eval y v
      ¬LinearIndependent ℝ ![D f x, D (L f) x, D (L (L f)) x]) ↔
    ∃ (p : ↥(MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4))
      (z : ↥(MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 6) × ℝ), v = Heat.sextic p z :=
  Heat.ordinary v

theorem rows {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (r : I → H) (b : I → ℝ) (M : ℝ) (hM : 0 ≤ M) :
    (∀ c : I →₀ ℝ,
      (Finsupp.linearCombination ℝ b c)^2 ≤
        M^2 * ⟪Finsupp.linearCombination ℝ r c, Finsupp.linearCombination ℝ r c⟫) ↔
    (∃ u : H, ‖u‖ ≤ M ∧ ∀ i, ⟪u, r i⟫ = b i) :=
  Heat.gram_test r b M hM

/-- The admissible fibre uses equality as real-valued functions and
ordinary derivatives. -/
def inFibre (p v : Heat.Poly) : Prop :=
  v.IsHomogeneous 6 ∧ L (Heat.realize v) = Heat.realize p ∧
    ∀ x, let f := Heat.realize v
         ¬LinearIndependent ℝ ![D f x, D (L f) x, D (L (L f)) x]

private lemma inFibre_iff (p v : Heat.Poly) :
    inFibre p v ↔ v.IsHomogeneous 6 ∧ Heat.lap v = p ∧ Heat.stays v := by
  change (v.IsHomogeneous 6 ∧ Heat.laplacian (Heat.realize v) = Heat.realize p ∧
    ∀ x, ¬LinearIndependent ℝ ![Heat.gradient (Heat.realize v) x,
      Heat.gradient (Heat.laplacian (Heat.realize v)) x,
      Heat.gradient (Heat.laplacian (Heat.laplacian (Heat.realize v))) x]) ↔ _
  simp only [Heat.laplacian_realize, Heat.gradient_realize]
  have inj (q r : Heat.Poly) : Heat.realize q = Heat.realize r ↔ q = r := by
    rw [funext_iff, MvPolynomial.funext_iff]
    rfl
  rw [inj]
  rfl

open Matrix

/-- Apart from two explicit exceptions the solutions over a quartic
are uniquely determined by two scalar measurements at the same point. -/
theorem quartic (p : MvPolynomial (Fin 3) ℝ) (hp : p.IsHomogeneous 4) :
    let g := Heat.realize p
    ((L g = 0 ∨ ∃ c : ℝ, ∀ x, g x = c * L g x ^ 2) ∧
      ∀ v : Heat.Poly, v.IsHomogeneous 6 → L (Heat.realize v) = g → inFibre p v) ∨
    (∃ a : R3, let n := a ⨯₃ (D g a ⨯₃ D (L g) a)
               n ≠ 0 ∧ ∀ v w, inFibre p v → inFibre p w →
                 Heat.realize v a = Heat.realize w a →
                 n ⬝ᵥ D (Heat.realize v) a = n ⬝ᵥ D (Heat.realize w) a → v = w) := by
  dsimp only
  have lap (q : Heat.Poly) : L (Heat.realize q) = Heat.realize (Heat.lap q) :=
    Heat.laplacian_realize q
  have grad (q : Heat.Poly) (x : R3) : D (Heat.realize q) x = Heat.grad q x :=
    Heat.gradient_realize q x
  simp only [lap, grad, inFibre_iff]
  rcases Heat.quartic_dichotomy p hp with ⟨h,all⟩ | ⟨a,h,uniq⟩
  · left
    constructor
    · rcases h with hq | ⟨c,hq⟩
      · left
        rw [hq]
        funext x
        simp [Heat.realize]
      · right
        refine ⟨c,fun x => ?_⟩
        have hx := congrArg (MvPolynomial.eval x) hq
        simpa only [Heat.realize, map_mul, map_pow, MvPolynomial.eval_C] using hx
    · intro v hv hl
      have e : Heat.lap v = p := by
        rw [MvPolynomial.funext_iff]
        exact fun x => congrFun hl x
      exact ⟨hv,e,all v e⟩
  · right
    refine ⟨a,h,?_⟩
    rintro v w ⟨hv,ev,sv⟩ ⟨hw,ew,sw⟩ h1 h2
    exact uniq v w hv hw ev ew sv sw (Prod.ext h1 h2)

section WeightedCone

open Heat.Flows Heat.Weighted Set

/-- The weighted cone on a Euclidean ball. Every classical heat flow
constant on connected fibre arcs is a one-dimensional profile. The
spanning condition is exactly independence of two of its first jets. -/
theorem weighted_classification {p : R3} {R : ℝ} {I : Set ℝ} {u : ℝ → Scalar}
    (hr : 0 < R) (hp : R ≤ p 1) (hi : IsOpen I) (hc : IsPreconnected I)
    (hn : I.Nonempty) :
    (BasicFlow (ball p R) I u ∧ ∀ x ∈ ball p R, Spanning u I x) ↔
    ∃ (c : ℝ) (F : Profile), OneDim F (s '' ball p R) I ∧
      (∀ t ∈ I, ∀ x ∈ ball p R, u t x = H x * F t (s x) + c) ∧
      ∀ z ∈ s '' ball p R, JetSpans F I z := by
  rw [spanning_classification hr hp hi hc hn]
  simp only [FlowForm,heat,and_assoc]

/-- Four positive modes give an analytic counterexample on every
upper half-space ball, with both notions of rank equal to three. -/
theorem weighted_cone {p : R3} {R : ℝ} {I : Set ℝ} (hr : 0 < R) (hp : R ≤ p 1)
    (hi : IsOpen I) (hn : I.Nonempty) :
    let B := ball p R
    (∀ x ∈ B, regular H Q x ∧ L H x = 0 ∧ L Q x = 0 ∧
      arcRank H Q B x = 3 ∧ globalRank H Q B x = 3) ∧
    AnalyticOnNhd ℝ (fun x : ℝ × R3 => signal 4 x.1 x.2) (I ×ˢ B) ∧
    CaloricOn B I (signal 4) ∧
    (∀ t ∈ I, basicOnArcs H Q B (signal 4 t)) ∧
    (∀ x ∈ B, Spanning (signal 4) I x) ∧
    ¬ ParallelEnvelope (signal 4) B I ∧ ¬ ThreeProducts (signal 4) B I := by
  obtain ⟨h,h'⟩ := ball_counterexample hr hp hi hn
  exact ⟨h,(signal_analytic 4).mono (fun _ hx => ⟨mem_univ _,ball_in_upper hp hx.2⟩),h'⟩

/-- The Gaussian is a counterexample on the stated ball. In the full
half-space it spans precisely away from the cross-section s = 0. -/
theorem weighted_gaussian {I : Set ℝ} (hi : IsOpen I) (hn : I.Nonempty)
    (ht : I ⊆ Ioi (0:ℝ)) :
    (∀ x ∈ upper, Spanning pulse I x ↔ s x ≠ 0) ∧
    (∀ x ∈ exampleBall, regular H Q x ∧ arcRank H Q exampleBall x = 3 ∧
      globalRank H Q exampleBall x = 3) ∧
    BasicFlow exampleBall I pulse ∧ (∀ x ∈ exampleBall, Spanning pulse I x) ∧
    ¬ ParallelEnvelope pulse exampleBall I ∧ ¬ ThreeProducts pulse exampleBall I :=
  ⟨fun _ hx => pulse_spanning hi hn ht hx,gaussian_counterexample hi hn ht⟩

end WeightedCone

section Helmholtz

open Heat.Flows Heat.Helmholtz
open scoped Topology

variable {B : Set R3} {a b c : Scalar} {μ₁ μ₂ μ₃ : ℝ}

/-- Question 9.3 on any connected open domain.  A regular pair stays
regular on its whole connected fibre, even if it is singular elsewhere. -/
theorem helmholtz_rank (h : Triple B a b c μ₁ μ₂ μ₃) (ho : IsOpen B)
    (hc : IsPreconnected B) :
    AnalyticOnNhd ℝ a B ∧ AnalyticOnNhd ℝ b B ∧ AnalyticOnNhd ℝ c B ∧
    (∀ x ∈ B, regular a b x → (∀ y ∈ arc a b B x, regular a b y ∧ c y = c x) ∧
      arcRank a b B x ≤ genericRank B a b c) ∧
    Generic B (fun x =>
      (regular a b x ∨ regular b c x ∨ regular c a x) ∧
      Computes B a b (genericRank B a b c) x ∧ Computes B b c (genericRank B a b c) x ∧
      Computes B c a (genericRank B a b c) x) ∧
    genericRank B a b c = genericRank B a c b ∧
    genericRank B a b c = genericRank B b a c ∧
    genericRank B a b c = genericRank B b c a ∧
    genericRank B a b c = genericRank B c a b ∧
    genericRank B a b c = genericRank B c b a :=
  ⟨Reg.eigen_analytic ho h.first,Reg.eigen_analytic ho h.second,Reg.eigen_analytic ho h.third,
    fun _ hx hr => ⟨fun y hy => ⟨(regular_arc h ho hx hr).reg y hy,
      arc_basic h ho hx hr y hy⟩,rank_bound h ho hx hr⟩,
    generic_simultaneous h ho hc,rank_permutations h ho hc⟩

/-- The five mutually exclusive cases are a constant mode, a dependent
nonconstant pair, and the pairwise-independent nonconstant triples of
generic rank one, two or three.  The Killing motion must be nonvanishing. -/
theorem helmholtz_partition (h : Triple B a b c μ₁ μ₂ μ₃) (ho : IsOpen B)
    (hc : IsPreconnected B) (hn : B.Nonempty) :
    (∃! i, Belongs B a b c i) ∧
    (Varying B a b c → genericRank B a b c ≤ 3) ∧
    (Constant B c → (∃ k : ℝ, (∀ x ∈ B, c x = k) ∧ μ₃ * k = 0) ∧
      ∀ x ∈ B, regular a b x) ∧
    (Symmetry B a b c ↔ genericRank B a b c = 1) ∧
    ((∃ d w : R3, (∀ x ∈ B, motion d w x ≠ 0) ∧ Kills B d w a ∧ Kills B d w b ∧
      Kills B d w c) ↔ genericRank B a b c = 1) :=
  ⟨Heat.Helmholtz.partition h ho hc,nonconstant_bound h ho hc,constant_mode h ho hn,
    symmetry_iff_one h ho hc hn,nonvanishing_iff_one h ho hc hn⟩

/-- The common spatial symmetry for analytic first integrals follows
from a single germ with basic Gram matrix and basic Laplacian. -/
theorem killing_rigidity {p : R3} (h : BasicPair a b p) (hc : IsPreconnected B) (hp : p ∈ B) :
    ∃ d w : R3, (d ≠ 0 ∨ w ≠ 0) ∧
      ∀ f : Scalar, AnalyticOnNhd ℝ f B → (∀ᶠ y in 𝓝 p, Z a b f y = 0) → Kills B d w f :=
  h.global_motion hc hp

/-- The complete dependent-pair normal form after permuting the modes.
On finite balls the distance can be chosen strictly positive everywhere. -/
theorem helmholtz_dependent {p : R3} {R : ℝ} (hr : 0 < R)
    (hd : μ₁ ≠ μ₂ ∧ μ₁ ≠ μ₃ ∧ μ₂ ≠ μ₃) (hv : Varying (ball p R) a b c) :
    Triple (ball p R) a b c μ₁ μ₂ μ₃ ∧ ¬ Active (ball p R) a b ↔
      ∃ A z F G, PairNormal (ball p R) a b c μ₁ μ₂ μ₃ A z F G ∧
        ∀ x ∈ ball p R, 0 < A.dist z x :=
  dependent_ball_iff hr hd hv

/-- On all of real three-space the common label must be a signed
linear coordinate. Neither a line nor a point can miss this domain. -/
theorem helmholtz_entire (hd : μ₁ ≠ μ₂ ∧ μ₁ ≠ μ₃ ∧ μ₂ ≠ μ₃)
    (hv : Varying Set.univ a b c) :
    Triple Set.univ a b c μ₁ μ₂ μ₃ ∧ ¬ Active Set.univ a b ↔
      ∃ d F G, PairNormal Set.univ a b c μ₁ μ₂ μ₃ (.plane d) 0 F G :=
  dependent_univ_iff hd hv

/-- All classes occur on actual open balls. -/
theorem helmholtz_examples : Realized .constant 4 ∧ Realized .dependent 1 ∧
    Realized .one 1 ∧ Realized .two 2 ∧ Realized .three 3 :=
  all_classes

/-- The rank-one classification by unit-speed translations, rotations off
their axes and screws of nonzero pitch. The functions are constant on
every connected piece of every orbit in the domain. -/
theorem helmholtz_orbits (h : Triple B a b c μ₁ μ₂ μ₃) (ho : IsOpen B)
    (hc : IsPreconnected B) (hn : B.Nonempty) :
    (∃ g : Generator, g.Admissible B ∧ g.Invariant B a ∧ g.Invariant B b ∧ g.Invariant B c) ↔
      genericRank B a b c = 1 :=
  orbit_iff_one h ho hc hn

/-- At every interior axis point of a genuine screw, each invariant mode
has a convergent Fourier–Bessel series on an entire cylinder about that
point, with the same coefficients for all heights and radii. -/
theorem fourier_bessel {u v w o : R3} {q h : ℝ} (F : Frame3 u v w)
    (ho : IsOpen B) (hf : EigenOn B a μ₁) (hq : q ≠ 0)
    (ha : (Generator.screw o w q).Admissible B)
    (hk : Kills B (Generator.screw o w q).linear (Generator.screw o w q).angular a)
    (hx : o + h • w ∈ B) :
    ∃ R > 0, Cyl.Tube B (o+h • w) u v w R ∧ ∃ c : ℤ → ℂ,
      ∀ z ∈ Set.Ioo (-R) R, ∀ r ∈ Set.Ico 0 R, ∀ θ : ℝ,
        HasSum (Cyl.expansionTerm μ₁ q c r θ z)
          (a (Cyl.rim (o+h • w + z • w) u v r θ) : ℂ) :=
  Cyl.helical_expansion F ho hf hq ha hk hx

/-- The radial normalization gives the classical Bessel function of
the first kind. It also covers the zero radial parameter. -/
theorem bessel_normalization (n : ℕ) (k : ℂ) (r : ℝ) :
    Complex.besselJ (n:ℂ) (k*r) = (k/2)^n * Cyl.regularBessel n (-(k^2)) r :=
  Cyl.besselJ_link n k r

section Continuation

open Heat.Helmholtz.Taylor Filter

variable {p x : R3} {R : ℝ} {P Q T : Jets}

/-- Convergence to the original mode on the whole Euclidean ball. -/
theorem helmholtz_series (ha : HasFPowerSeriesAt a P p) (h : EigenOn (ball p R) a μ₁)
    (hx : x ∈ ball p R) : HasSum (fun n => piece P n (x-p)) (a x) :=
  expansion ha h hx

/-- An exact germ test using real homogeneous coefficients on smaller balls. -/
theorem helmholtz_extension (hr : 0 < R) (ha : HasFPowerSeriesAt a P p)
    (he : ∀ᶠ y in 𝓝 p, Heat.laplacian a y = μ₁ * a y) :
    ((∃ g, EigenOn (ball p R) g μ₁ ∧ g =ᶠ[𝓝 p] a) ↔ Growth P R) ∧
    ((∃ g, EigenOn Set.univ g μ₁ ∧ g =ᶠ[𝓝 p] a) ↔ EntireGrowth P) ∧
    (∀ g, EigenOn (ball p R) g μ₁ → g =ᶠ[𝓝 p] a → Set.EqOn g (extension p P) (ball p R)) :=
  ⟨extends_iff ha he,entire_iff ha he,fun _ => unique_formula hr ha⟩

/-- The sole additional global test for a triple is strict positivity
of the sum of its squared minors, evaluated on the three Taylor sums. -/
theorem helmholtz_triple_extension (hr : 0 < R) (ho : IsOpen B) (hp : p ∈ B)
    (h : Triple B a b c μ₁ μ₂ μ₃) (ha : HasFPowerSeriesAt a P p)
    (hb : HasFPowerSeriesAt b Q p) (hc : HasFPowerSeriesAt c T p) :
    ((∃ u v w, Triple (ball p R) u v w μ₁ μ₂ μ₃ ∧ Matches p a b c u v w) ↔
      Test (ball p R) p (fun S => Growth S R) P Q T) ∧
    ((∃ u v w, Triple Set.univ u v w μ₁ μ₂ μ₃ ∧ Matches p a b c u v w) ↔
      Test Set.univ p EntireGrowth P Q T) :=
  ⟨(ball_law hr).triple_iff ho hp h ha hb hc,univ_law.triple_iff ho hp h ha hb hc⟩

end Continuation

/-- The constant null-line product family has generic rank three
for every regular holomorphic profile on the projected domain. -/
theorem holomorphic_product {α β : ℝ} {h : ℂ → ℂ} (ho : IsOpen B)
    (hc : IsPreconnected B) (hb : B.Nonempty)
    (hd : α^2 ≠ β^2 ∧ α^2 ≠ (α+β)^2 ∧ β^2 ≠ (α+β)^2)
    (ha : ∀ x ∈ B, AnalyticAt ℂ h (Hol.proj x))
    (hn : ∀ x ∈ B, deriv h (Hol.proj x) ≠ 0) :
    Triple B (Hol.firstMode α h) (Hol.secondMode β h) (Hol.productMode α β h)
      (α^2) (β^2) ((α+β)^2) ∧
    Belongs B (Hol.firstMode α h) (Hol.secondMode β h) (Hol.productMode α β h) .three :=
  ⟨Hol.product_triple hd ha hn,Hol.product_class ho hc hb hd ha hn⟩

/-- The cubic family has rank three generically for every regular
holomorphic profile. Its image satisfies no nonzero quadratic relation. -/
theorem holomorphic_cubic {s : ℝ} {h : ℂ → ℂ} (ho : IsOpen B)
    (hc : IsPreconnected B) (hb : B.Nonempty) (hs : s ≠ 0)
    (ha : ∀ x ∈ B, AnalyticAt ℂ h (Hol.proj x))
    (hn : ∀ x ∈ B, deriv h (Hol.proj x) ≠ 0) :
    Triple B (Hol.Cube.inputA h) (Hol.Cube.inputB s h) (Hol.Cube.outC s h) 1 4 9 ∧
    Belongs B (Hol.Cube.inputA h) (Hol.Cube.inputB s h) (Hol.Cube.outC s h) .three ∧
    Hol.Cube.NoQuadric B (Hol.Cube.inputA h) (Hol.Cube.inputB s h) (Hol.Cube.outC s h) :=
  Hol.Cube.cubic_class ho hc hb hs ha hn

/-- Distinct Helmholtz eigenvalues exclude persistent variation by
pure scaling on any open patch. -/
theorem gram_stationary (ho : IsOpen B) (ha : EigenOn B a μ₁)
    (hb : EigenOn B b μ₂) (hd : μ₁ ≠ μ₂) :
    pairRank B a b = 1 ↔ ∀ x ∈ B, Fiber.variation a b x = 0 :=
  Fiber.stationary_iff ho ha hb hd

/-- The normalized rank-two charts use three fixed label choices.
Their Gram coefficients descend analytically, with positive resultant,
and the remaining mode satisfies the two reduced equations. -/
theorem helmholtz_line (h : Triple B a b c μ₁ μ₂ μ₃) (ho : IsOpen B)
    (hc : IsPreconnected B) (h₂ : Belongs B a b c .two) :
    Generic B (Fiber.Atlas a b c μ₁ μ₂ μ₃) :=
  Fiber.generic_atlas h ho hc ((active_rank h ho hc h₂.2.1.1).trans h₂.2.2)

/-- On each ordinary chart the two reduced equations are necessary
and sufficient for the Helmholtz equation on a local profile. -/
theorem helmholtz_line_iff {x : R3} {C D : Labels → R3} {W : Labels → Labels}
    {F : Labels → ℝ} (h : Fiber.Ordinary a b x C D W)
    (hf : AnalyticAt ℝ F (pair a b x)) :
    (∀ᶠ y in 𝓝 x, Heat.laplacian (F ∘ pair a b) y = μ₃ * F (pair a b y)) ↔
    ∀ᶠ q in 𝓝 (pair a b x), Fiber.FlowEquation C D W F μ₃ q :=
  h.equivalence hf

/-- A fixed ordinary line and drift determine any analytic Helmholtz
profile by its value, gradient and one linear Hessian component. -/
theorem helmholtz_profile_jet {C D : Labels → R3} {W : Labels → Labels}
    {F G : Labels → ℝ} {p : Labels} (h : Fiber.Pencil C D W p)
    (hf : AnalyticAt ℝ F p) (hg : AnalyticAt ℝ G p)
    (he : ∀ᶠ q in 𝓝 p, Fiber.FlowEquation C D W F μ₃ q)
    (he' : ∀ᶠ q in 𝓝 p, Fiber.FlowEquation C D W G μ₃ q)
    (hd : Fiber.profileData C F p = Fiber.profileData C G p) : F =ᶠ[𝓝 p] G :=
  h.unique hf hg he he' hd

/-- At a fixed eigenvalue, at most four independent global
completions of a rank-two pair are possible. -/
theorem helmholtz_five_modes (ho : IsOpen B) (hc : IsPreconnected B)
    (ha : EigenOn B a μ₁) (hb : EigenOn B b μ₂) (hd : μ₁ ≠ μ₂)
    (hr : pairRank B a b = 2) (f : Fin 5 → Scalar)
    (he : ∀ i, EigenOn B (f i) μ₃) (hz : ∀ i, ∀ x ∈ B, Z a b (f i) x = 0) :
    ∃ r : Fin 5 → ℝ, (∃ i, r i ≠ 0) ∧ ∀ x ∈ B, ∑ i, r i*f i x = 0 :=
  Fiber.five_modes ho hc ha hb hd hr f he hz

/-- Every class-five triple admits normalized analytic profile
equations with nonvanishing Hessian on a dense open set. -/
theorem helmholtz_plane (h : Triple B a b c μ₁ μ₂ μ₃) (ho : IsOpen B)
    (hc : IsPreconnected B) (h₃ : Belongs B a b c .three) :
    Generic B (Fiber.PlaneAtlas a b c μ₁ μ₂ μ₃) :=
  Fiber.generic_plane h ho hc ((active_rank h ho hc h₃.2.1.1).trans h₃.2.2) h₃.1.2.2

theorem helmholtz_plane_iff {x : R3} {i : Fin 3} {N : Labels → R3} {W : Labels → Labels}
    {A F : Labels → ℝ} (h : Fiber.PlaneSystem a b i x N A W)
    (hf : AnalyticAt ℝ F (pair a b x)) :
    (∀ᶠ y in 𝓝 x, Heat.laplacian (F ∘ pair a b) y = μ₃ * F (pair a b y)) ↔
    ∀ᶠ q in 𝓝 (pair a b x), Fiber.PlaneEquation i N A W F μ₃ q :=
  h.equivalence hf

/-- For a rank-three pair with invertible Hessian direction somewhere,
every nonconstant completion has the same new eigenvalue. Scaling and
an additive harmonic constant are the only freedom. -/
theorem helmholtz_unique_completion {d : Scalar} {σ : ℝ}
    (h : Triple B a b c μ₁ μ₂ μ₃) (h' : Triple B a b d μ₁ μ₂ σ)
    (ho : IsOpen B) (hc : IsPreconnected B) (hr : pairRank B a b = 3)
    (hn : ¬ Constant B c) (hn' : ¬ Constant B d)
    (hw : ∃ x ∈ B, Bivariate.discriminant (wedge a b x) ≠ 0) :
    μ₃ = σ ∧ ∃ t k : ℝ, t ≠ 0 ∧ μ₃*k = 0 ∧ ∀ x ∈ B, d x = t*c x+k :=
  Fiber.unique_third h h' ho hc hr hn hn' hw

open Fiber.Sharp in
/-- The four-dimensional bound is sharp for every positive new
eigenvalue over the same pair on the half-space. -/
theorem helmholtz_four_modes {k : ℝ} (hk : k ≠ 0) (h₁ : 1 ≠ k^2) :
    pairRank half product Heat.Flows.Parallel.exponential = 2 ∧
    (∀ i, Triple half product Heat.Flows.Parallel.exponential (four k i) 0 1 (k^2) ∧
      Belongs half product Heat.Flows.Parallel.exponential (four k i) .two) ∧
    ∀ r : Fin 4 → ℝ, (∀ x ∈ half, ∑ i, r i*four k i x = 0) → ∀ i, r i = 0 :=
  sharp hk h₁

/-- The same uniqueness holds for a fixed normal, even singular. -/
theorem helmholtz_fixed_completion {d : Scalar} {σ : ℝ}
    (h : Triple B a b c μ₁ μ₂ μ₃) (h' : Triple B a b d μ₁ μ₂ σ)
    (ho : IsOpen B) (hc : IsPreconnected B) (h₃ : Belongs B a b c .three)
    (hn' : ¬ Constant B d) (hf : Fiber.Singular.FixedNormal B a b) :
    μ₃ = σ ∧ ∃ t k : ℝ, t ≠ 0 ∧ μ₃*k = 0 ∧ ∀ x ∈ B, d x = t*c x+k := by
  obtain ⟨x,hx,hx'⟩ := h₃.2.1.2.2
  exact Fiber.Singular.fixed_completion h h' ho hc
    ((active_rank h ho hc h₃.2.1.1).trans h₃.2.2) h₃.1.2.2 hn'
    ⟨x,hx,regular_swap hx'⟩ h₃.2.1.2.1 hf

/-- At most two independent completions per eigenvalue modulo
constants for every class-five triple. -/
theorem helmholtz_three_modes {σ : ℝ} (h : Triple B a b c μ₁ μ₂ μ₃) (ho : IsOpen B)
    (hc : IsPreconnected B) (h₃ : Belongs B a b c .three)
    (g : Fin 3 → Scalar) (he : ∀ i, EigenOn B (g i) σ)
    (hz : ∀ i, ∀ y ∈ B, Z a b (g i) y = 0) :
    ∃ r : Fin 3 → ℝ, (∃ i, r i ≠ 0) ∧ ∃ k : ℝ, σ*k = 0 ∧
      ∀ y ∈ B, ∑ i, r i * g i y = k := by
  obtain ⟨x,hx,hx'⟩ := h₃.2.1.2.2
  exact Fiber.Singular.all_three_modes h ho hc ((active_rank h ho hc h₃.2.1.1).trans h₃.2.2)
    h₃.1.2.2 ⟨x,hx,regular_swap hx'⟩ h₃.2.1.2.1 g he hz

/-- The complete basic spectrum outside the moving singular case.
The three original modes are the only nonconstant eigenfunctions up to
scaling and a possible harmonic shift. -/
theorem helmholtz_simple_spectrum
    (h : Triple B a b c μ₁ μ₂ μ₃) (ho : IsOpen B) (hc : IsPreconnected B)
    (h₃ : Belongs B a b c .three)
    (hw : (∃ x ∈ B, Bivariate.discriminant (wedge a b x) ≠ 0) ∨
      Fiber.Singular.FixedNormal B a b) :
    Fiber.SimpleSpectrum B a b c μ₁ μ₂ μ₃ := by
  have hr := (active_rank h ho hc h₃.2.1.1).trans h₃.2.2
  rcases hw with hh|hf
  · exact Fiber.invertible_spectrum h ho hc hr h₃.1.2.2 hh
  obtain ⟨x,hx,hx'⟩ := h₃.2.1.2.2
  exact Fiber.Singular.fixed_spectrum h ho hc hr h₃.1.2.2
    ⟨x,hx,regular_swap hx'⟩ h₃.2.1.2.1 hf

open Heat.Weighted Fiber.Cone in
/-- Sharpness of the two-mode bound at every real eigenvalue. Over
the pair H, H exp(s) all nonzero combinations at a new eigenvalue
give class-five triples, even on arbitrary connected open patches. -/
theorem helmholtz_cone_spectrum (ho : IsOpen B) (hc : IsPreconnected B)
    (hB : B ⊆ upper) (hn : B.Nonempty) :
    pairRank B H (mode Real.exp) = 3 ∧ ¬ Fiber.Singular.FixedNormal B H (mode Real.exp) ∧
    (∀ y ∈ B, Bivariate.discriminant (wedge H (mode Real.exp) y) = 0) ∧
    ∀ σ, ∃ v w, Fundamental B σ v w :=
  Fiber.Cone.sharp ho hc hB hn

/-- Generic rank three for classical heat systems. A single ordered
pair of actual snapshots gives either the four-dimensional spatial
bound, the affine case, or a common parallel or curved envelope for
the whole spatial space on a dense open set. -/
theorem heat_envelopes {I : Set ℝ} {u : ℝ → Scalar} (h : Snapshot.System B I a b u)
    (hr : IsGreatest (arcRank a b B '' B) 3) :
    ∃ t ∈ I, ∃ s ∈ I, Active B (u t) (u s) ∧ pairRank B (u t) (u s) = 3 ∧
      Fiber.Envelope.Classification B a b (u t) (u s) :=
  Fiber.Envelope.classify h hr

open Fiber.Envelope in
/-- A straight ruling is equivalent to an arbitrary analytic profile
in one linear label plus a linear transverse term. -/
theorem heat_parallel_iff {p : Labels} {F : Labels → ℝ} (hf : AnalyticAt ℝ F p) (r : ℝ) :
    Ruled (Bivariate.scalar p r) (Bivariate.atPoint hf) ↔ Parallel r F p :=
  parallel_iff hf r

open Fiber.Envelope in
/-- In a regular moving slope chart the envelope formula with its
two one-dimensional derivative constraints is necessary and sufficient. -/
theorem heat_curved_iff {p : Labels} {T F : Labels → ℝ} {P : ℝ → ℝ}
    (ht : Parameter T p) (hr : Ruling (Bivariate.atPoint ht.ana))
    (hp : SupportLaw T p P) (hf : AnalyticAt ℝ F p) :
    Ruled (Bivariate.atPoint ht.ana) (Bivariate.atPoint hf) ↔ Curved T P F p :=
  curved_iff ht hr hp hf

/-- The same ordered snapshots work on the whole domain. A parallel
coefficient is globally unique, and each connected open regular
region in the moving case has one common analytic support function.
Level sets of the scalar parameter may be disconnected. -/
theorem heat_envelopes_global {I : Set ℝ} {u : ℝ → Scalar} (h : Snapshot.System B I a b u)
    (hr : IsGreatest (arcRank a b B '' B) 3) :
    ∃ t ∈ I, ∃ s ∈ I, Active B (u t) (u s) ∧ pairRank B (u t) (u s) = 3 ∧
      Fiber.Envelope.Classification B a b (u t) (u s) ∧
      Fiber.Envelope.GlobalCase B a b (u t) (u s) :=
  Fiber.Envelope.global_classification h hr

/-- The persistent constant null line (1,i,0), with the additional
Wirtinger equation on the slope, characterizes the holomorphic product
family on connected open domains with connected vertical slices. -/
theorem holomorphic_product_iff (ho : IsOpen B) (hc : IsPreconnected B) (hn : B.Nonempty)
    (hs : Null.ConnectedSlices B) :
    Null.ConstantLine B a b c μ₁ μ₂ μ₃ ↔
      ∃ α β d γ h, α^2 = μ₁ ∧ β^2 = μ₂ ∧ (α+β)^2 = μ₃ ∧ Null.Form B a b c α β d γ h :=
  Null.constant_line_iff ho hc hn hs

/-- For a fixed ordering and the actual three modes, both exponents,
both scale factors and the holomorphic function are uniquely determined. -/
theorem holomorphic_product_unique {α β d γ α' β' d' γ' : ℝ} {h k : ℂ → ℂ}
    (hf : Null.Form B a b c α β d γ h) (hg : Null.Form B a b c α' β' d' γ' k)
    (ho : IsOpen B) (hc : IsPreconnected B) (hn : B.Nonempty) :
    α = α' ∧ β = β' ∧ d = d' ∧ γ = γ' ∧ Set.EqOn h k (Hol.proj '' B) :=
  hf.unique hg ho hc hn

/-- The cubic satisfies the same persistent null trace and determinant.
Its slope has nonzero Wirtinger derivative everywhere, and the fixed
line is noncharacteristic on a dense open subset. -/
theorem holomorphic_cubic_line {h : ℂ → ℂ} {r : ℝ}
    (ho : IsOpen B) (hc : IsPreconnected B) (hn : B.Nonempty)
    (hr : r ≠ 0) (ha : ∀ x ∈ B, AnalyticAt ℂ h (Hol.proj x))
    (hd : ∀ x ∈ B, deriv h (Hol.proj x) ≠ 0) :
    (∀ x ∈ B, Null.CubicLine (Hol.Cube.inputA h) (Hol.Cube.inputB r h) (Hol.Cube.outC r h) x) ∧
      Generic B (Null.Noncharacteristic (Hol.Cube.inputA h) (Hol.Cube.inputB r h)) :=
  Null.cubic_ordinary ho hc hn hr ha hd

/-- At ordinary rank-three points a menu of three real directions
detects every invertible or moving Hessian. The imaginary direction
is a suitable nonzero multiple of the fibre tangent. -/
theorem helmholtz_symbol_detection (h : Triple B a b c μ₁ μ₂ μ₃) (ho : IsOpen B)
    (hc : IsPreconnected B) (hr : RankCase B a b c 3) :
    Generic B (fun x => ∀ F, AnalyticAt ℝ F (pair a b x) → Symbol.Changing F (pair a b x) →
      Symbol.Detected a b F x) :=
  Symbol.generic_detection ho hc h hr

/-- Along a noncharacteristic line, equality of spatial jets through
order three fixes the ordered triple on the whole connected domain. -/
theorem helmholtz_third_jet {p u v : R3} {F : Labels → ℝ}
    (h : Triple B a b c μ₁ μ₂ μ₃) (ho : IsOpen B) (hc : IsPreconnected B) (hp : p ∈ B)
    (hf : AnalyticAt ℝ F (pair a b p)) (hg : c =ᶠ[𝓝 p] F ∘ pair a b)
    (hn : Symbol.IsNull u v) (hv : Symbol.offHorizontal a b p u v)
    (hd : Symbol.pF u v a b F p ≠ 0) :
    Line.Determines B a b c μ₁ μ₂ μ₃ p (Line.normal u v) :=
  Line.graph_uniqueness ho hc hp h hf hg hn hv hd

/-- On the invertible and moving branches one of three candidate
unit line directions suffices at ordinary rank-three points. -/
theorem helmholtz_three_lines (h : Triple B a b c μ₁ μ₂ μ₃) (ho : IsOpen B)
    (hc : IsPreconnected B) (hr : RankCase B a b c 3) :
    Generic B (fun x => ∃ F : Labels → ℝ, AnalyticAt ℝ F (pair a b x) ∧
      c =ᶠ[𝓝 x] F ∘ pair a b ∧
      (Symbol.Changing F (pair a b x) → Line.Menu B a b c μ₁ μ₂ μ₃ x)) :=
  Line.generic_line ho hc h hr

/-- With the third jet fixed, the homogeneous fourth-order space
has real dimension at most twelve. Twelve explicit linear readings
distinguish all actual fourth jets over the chosen third jet. -/
theorem helmholtz_twelve {p u v : R3} {F : Labels → ℝ}
    (h : Triple B a b c μ₁ μ₂ μ₃) (ho : IsOpen B) (hp : p ∈ B)
    (hf : AnalyticAt ℝ F (pair a b p)) (hg : c =ᶠ[𝓝 p] F ∘ pair a b)
    (hn : Symbol.IsNull u v) (hv : Symbol.offHorizontal a b p u v)
    (hd : Symbol.pF u v a b F p ≠ 0) :
    ∃ H : Line.Chart a b c (Bivariate.step e₁ F ∘ pair a b) (Bivariate.step e₂ F ∘ pair a b) u v p,
      Line.Twelve ho hp h H :=
  Line.graph_twelve ho hp h hf hg hn hv hd

/-- Seven polynomial rows from the Jacobian cofactors suffice
for determination by a single twelfth-order jet when the leading
minor has degree twelve and the rows have full rank at each finite
complex null parameter. Neither triple needs a chosen graph. -/
theorem helmholtz_seven_rows {p : R3} {d e f : Scalar}
    (h : Triple B a b c μ₁ μ₂ μ₃) (h' : Triple B d e f μ₁ μ₂ μ₃)
    (ho : IsOpen B) (hc : IsPreconnected B) (hp : p ∈ B)
    (hr : Conic.Closed (Line.input ho hp h)) (hj : Line.Agree 12 a b c d e f p) :
    Set.EqOn d a B ∧ Set.EqOn e b B ∧ Set.EqOn f c B :=
  Conic.unique ho hc hp h h' hr hj

/-- If a single pair of simple exceptional parameters remains,
the space of admissible next jets has at most two real dimensions
at every order from thirteen on. -/
theorem helmholtz_two_parameters {p : R3} {n : ℕ} {z w : ℂ} {i j : Fin 3}
    (h : Triple B a b c μ₁ μ₂ μ₃) (ho : IsOpen B) (hp : p ∈ B) (hn : 12 ≤ n)
    (hl : (Conic.leading (Conic.roots (Line.input ho hp h))).natDegree = 12)
    (hs : Conic.Pair (Conic.family (Conic.roots (Line.input ho hp h))) z w i j) :
    Conic.Two n ho hp h :=
  Conic.two ho hp h hn hl hs

/-- Coordinate-independent rank test on the complex isotropic cone.
A nonzero first-three determinant is required in just one direction. -/
theorem helmholtz_intrinsic {p : R3} {d e f : Scalar}
    (h : Triple B a b c μ₁ μ₂ μ₃) (h' : Triple B d e f μ₁ μ₂ μ₃)
    (ho : IsOpen B) (hc : IsPreconnected B) (hp : p ∈ B)
    (hr : Conic.Intrinsic (Line.input ho hp h)) (hj : Line.Agree 12 a b c d e f p) :
    Set.EqOn d a B ∧ Set.EqOn e b B ∧ Set.EqOn f c B :=
  Conic.intrinsic_unique ho hc hp h h' hr hj

/-- For a moving rank-one Hessian, non-umbilicity and a nonstationary
Gram matrix imply the full null test using rows of orders zero to four. -/
theorem helmholtz_moving_seed {p : R3} {d e f : Scalar} {F : Labels → ℝ} {v w : Labels}
    (h : Triple B a b c μ₁ μ₂ μ₃) (h' : Triple B d e f μ₁ μ₂ μ₃)
    (ho : IsOpen B) (hc : IsPreconnected B) (hp : p ∈ B)
    (hd : Symbol.deviation a b p ≠ 0) (hf : AnalyticAt ℝ F (pair a b p))
    (hg : c =ᶠ[𝓝 p] F ∘ pair a b) (hm : Symbol.Moving F v w (pair a b p))
    (hn : Conic.Nonumbilic (Bivariate.step v F ∘ pair a b) p)
    (hj : Line.Agree 12 a b c d e f p) : Set.EqOn d a B ∧ Set.EqOn e b B ∧ Set.EqOn f c B :=
  Conic.intrinsic_unique ho hc hp h h' (Conic.moving_seed ho hp h hd hf hg hm hn) hj

/-- On the moving rank-one branch of a rank-three triple, the
twelfth-order jet at a generic point determines the ordered triple
on the entire connected domain. No curvature assumption remains. -/
theorem helmholtz_moving
    (h : Triple B a b c μ₁ μ₂ μ₃) (ho : IsOpen B) (hc : IsPreconnected B)
    (hr : RankCase B a b c 3) :
    Generic B (fun x => Umbilic.MovingAt a b c x → ∀ d e f, Triple B d e f μ₁ μ₂ μ₃ →
      Line.Agree 12 a b c d e f x → Set.EqOn d a B ∧ Set.EqOn e b B ∧ Set.EqOn f c B) :=
  Umbilic.unique h ho hc hr

/-- One successful isotropic test anywhere implies jet determination
on a dense open subset of the entire connected domain. -/
theorem helmholtz_propagation {p : R3}
    (h : Triple B a b c μ₁ μ₂ μ₃) (ho : IsOpen B) (hc : IsPreconnected B)
    (hp : p ∈ B) (hd : Conic.Intrinsic (Line.input ho hp h)) :
    Generic B (fun x => ∀ d e f, Triple B d e f μ₁ μ₂ μ₃ →
      Line.Agree 12 a b c d e f x → Set.EqOn d a B ∧ Set.EqOn e b B ∧ Set.EqOn f c B) :=
  Conic.generic_unique ho hc h hp hd.projective.decisive

/-- One moving rank-one chart suffices. The generic determining
points may lie outside its domain and in different fibre components. -/
theorem helmholtz_moving_global {p : R3}
    (h : Triple B a b c μ₁ μ₂ μ₃) (ho : IsOpen B) (hc : IsPreconnected B)
    (hr : RankCase B a b c 3) (hp : p ∈ B) (hm : Umbilic.MovingAt a b c p) :
    Generic B (fun x => ∀ d e f, Triple B d e f μ₁ μ₂ μ₃ →
      Line.Agree 12 a b c d e f x → Set.EqOn d a B ∧ Set.EqOn e b B ∧ Set.EqOn f c B) :=
  Conic.moving_global ho hc h hr hp hm


/-- Exact fixed-direction alternative on a connected open domain.
The two scalar charts cover even the singular sets of the input pair.
The shear constants are unique in a given ordering, and the scalar
profiles are global on each connected chart region. -/
theorem helmholtz_fixed_charts
    (h : Triple B a b c μ₁ μ₂ μ₃) (ho : IsOpen B) (hc : IsPreconnected B)
    (hr : RankCase B a b c 3) :
    (Fiber.Singular.FixedNormal B a b ∧ ∀ y ∈ B, Bivariate.discriminant (wedge a b y) = 0) ↔
      Cylinder.Sheared B a b c μ₁ μ₂ μ₃ ∨ Cylinder.Sheared B b a c μ₂ μ₁ μ₃ :=
  Cylinder.fixed_iff h ho hc hr

/-- Reversible scalar second-order system in r, with an analytic profile G.
Both unsheared modes and the second eigenfunction are reconstructed. -/
theorem helmholtz_scalar {s : Cylinder.Spec} {r : Scalar} {G : ℝ → ℝ}
    (ho : IsOpen B) (hs : s.Distinct) :
    (∀ x ∈ B, s.ScalarSystem r G x) ↔
      (∀ x ∈ B, Cylinder.Data s r G x ∧ regular r (s.mode G r) x) ∧
      Triple B (s.left G r) (s.mode G r) (s.right G r) s.μ s.ν s.σ :=
  Cylinder.scalar_iff ho hs

/-- A solution of the scalar system already has three active pairs,
and its label and squared speed are independent. One nonzero wedge
detects exactly the generic rank-three branch. -/
theorem helmholtz_scalar_rank {s : Cylinder.Spec} {r : Scalar} {G : ℝ → ℝ}
    (ho : IsOpen B) (hc : IsPreconnected B) (hn : B.Nonempty)
    (hs : s.Distinct) (h : ∀ x ∈ B, s.ScalarSystem r G x) :
    let a := s.left G r
    let b := s.mode G r
    let c := s.right G r
    IndependentPairs B a b c ∧
      (∀ x ∈ B, regular r (speedSq r) x) ∧
      (∀ x ∈ B, wedge a b x = wedge a b x 0 • Cylinder.direction s.k) ∧
      (RankCase B a b c 3 ↔ HasNonzero B (wedge a b)) :=
  Cylinder.criterion ho hc hn hs h


/-- When the two binary symbols have no common projective zero,
four spatial derivatives of the label and six derivatives of its
one-variable profile determine both analytic germs. -/
theorem helmholtz_scalar_germ {s : Cylinder.Spec} {r t : Scalar} {G H : ℝ → ℝ} {p : R3}
    (ha : ScalarJet.Solution s r G p) (hb : ScalarJet.Solution s t H p)
    (ht : ha.field.Test) (hj : ScalarJet.Agree r t G H p) : ScalarJet.Same s r t G H p :=
  ScalarJet.determined ha hb ht hj

/-- The same scalar jets suffice for global equality of the ordered
triple, including across points outside the seed charts. -/
theorem helmholtz_scalar_global {s : Cylinder.Spec} {r t d e f : Scalar} {G H : ℝ → ℝ} {p : R3}
    (ho : IsOpen B) (hc : IsPreconnected B) (hp : p ∈ B)
    (h : Triple B a b c s.μ s.ν s.σ) (h' : Triple B d e f s.μ s.ν s.σ)
    (ha : ScalarJet.Chart s a b c r G p) (hb : ScalarJet.Chart s d e f t H p)
    (ht : ha.solution.field.Test) (hj : ScalarJet.Agree r t G H p) :
    Set.EqOn d a B ∧ Set.EqOn e b B ∧ Set.EqOn f c B :=
  ScalarJet.global ho hc hp h h' ha hb ht hj


/-- Every ordinary scalar solution has a dense open locus of finite
states. If the two binary symbols have a common root, a single marked
complex parameter suffices, also in the double-root case. -/
theorem helmholtz_scalar_cells {s : Cylinder.Spec} {r : Scalar} {G : ℝ → ℝ}
    (ho : IsOpen B) (h : ∀ x ∈ B, s.ScalarSystem r G x) :
    Generic B (ScalarJet.Labeled s r G) :=
  ScalarJet.coverage ho h

/-- Within a marked cell the root functions need only agree at the
seed. The two analytic germs follow from the order-four spatial and
order-six profile jets. -/
theorem helmholtz_scalar_marked {s : Cylinder.Spec} {r t : Scalar} {G H : ℝ → ℝ}
    {p : R3} {I : ScalarJet.Cell}
    (ha : ScalarJet.Solution s r G p) (hb : ScalarJet.Solution s t H p)
    (hi : I.Valid ha.field) (hj : I.Valid hb.field) (h : ScalarJet.Agree r t G H p) :
    ScalarJet.Same s r t G H p :=
  ScalarJet.germ_cell ha hb hi hj h

/-- Complete finite determination for the fixed rank-one direction.
One of the input orderings admits unique shear constants. On both
the primary and reversed charts, a generic finite state determines
the ordered triple on the entire connected domain. -/
theorem helmholtz_fixed_global (h : Triple B a b c μ₁ μ₂ μ₃) (ho : IsOpen B)
    (hc : IsPreconnected B) (hr : RankCase B a b c 3)
    (hf : Fiber.Singular.FixedNormal B a b)
    (hz : ∀ y ∈ B, Bivariate.discriminant (wedge a b y) = 0) :
    ScalarJet.Determined B a b c μ₁ μ₂ μ₃ ∨ ScalarJet.Determined B b a c μ₂ μ₁ μ₃ :=
  ScalarJet.fixed_global h ho hc hr hf hz


/-- Invertible Hessians. On any chart, valid seeds are arbitrarily
close. Horizontal null directions have full rank, and any rank loss
off the horizontal plane comes with an analytic root selection. -/
theorem helmholtz_invertible_seeds {F : Labels → ℝ} {x : R3}
    (ho : IsOpen B) (hc : IsPreconnected B) (hx : x ∈ B)
    (h : Triple B a b c μ₁ μ₂ μ₃) (hr : RankCase B a b c 3)
    (hf : AnalyticAt ℝ F (pair a b x)) (hg : c =ᶠ[𝓝 x] F ∘ pair a b)
    (hi : Null.detH F (pair a b x) ≠ 0) :
    ∃ᶠ y in 𝓝 x, ∃ hy : y ∈ B, ∃ s : Invertible.Sheet (Line.input ho hy h),
      Invertible.Valid s ∧ s.det = Null.detH F (pair a b y) :=
  Invertible.frequent_valid ho hc hx h hr hf hg hi

/-- For each fixed chart, at a residual set of seeds all valid
competitors agreeing through any order n ≥ 12 have their next jets
in an affine space of real dimension at most two. The dimension is
zero unless the Hessian satisfies the Hermitian balance condition
at an exceptional null line. -/
theorem helmholtz_invertible_bound (ho : IsOpen B) (hc : IsPreconnected B)
    (h : Triple B a b c μ₁ μ₂ μ₃) (hr : RankCase B a b c 3) (F : Labels → ℝ) :
    ∀ᶠ x in _root_.residual R3, ∀ hx : x ∈ B,
      AnalyticAt ℝ F (pair a b x) → c =ᶠ[𝓝 x] F ∘ pair a b →
      Null.detH F (pair a b x) ≠ 0 →
      ∃ s : Invertible.Sheet (Line.input ho hx h), Invertible.Valid s ∧
        s.det = Null.detH F (pair a b x) ∧ Invertible.Two ho hx h s :=
  Invertible.residual_valid ho hc h hr F

/-- Outside the balance condition, agreement through order twelve
at a single valid seed of both solutions implies global equality.
Positive determinant is sufficient to exclude balance. -/
theorem helmholtz_invertible_global {d e f : Scalar} {x : R3}
    (ho : IsOpen B) (hc : IsPreconnected B) (hx : x ∈ B)
    (h : Triple B a b c μ₁ μ₂ μ₃) (k : Triple B d e f μ₁ μ₂ μ₃)
    {s : Invertible.Sheet (Line.input ho hx h)} (hs : Invertible.Valid s)
    (hk : Invertible.Ordinary (Line.input ho hx k))
    (hn : 0 < s.det ∨ Invertible.OffBalance s) (hj : Line.Agree 12 a b c d e f x) :
    Set.EqOn d a B ∧ Set.EqOn e b B ∧ Set.EqOn f c B :=
  Invertible.unique ho hc hx h k hs hk (hn.elim Invertible.off_of_positive id) hj

/-- A single invertible graph patch gives valid comparison charts on
a dense open subset of the entire connected domain. The individual
patches need not share a profile. -/
theorem helmholtz_invertible_atlas (ho : IsOpen B) (hc : IsPreconnected B)
    (h : Triple B a b c μ₁ μ₂ μ₃) (hr : RankCase B a b c 3)
    (hi : Branch.HasInverse B a b c) :
    Generic B (Invertible.Patch ho h) :=
  Branch.controls ho hc h hr .invertible hi

/-- Every class-five triple on a connected domain has exactly one
Hessian type. At invertible charts the next-order data above order
twelve have at most two real parameters. For moving singular charts
the twelfth jet suffices. Fixed singular charts have the unique shear
and the scalar fourth and sixth jet tests in one of the two orders. -/
theorem helmholtz_class_five (ho : IsOpen B) (hc : IsPreconnected B)
    (h : Triple B a b c μ₁ μ₂ μ₃) (hr : RankCase B a b c 3) :
    (∃! k, Branch.Kind.Applies B a b c k) ∧
      ∀ k, Branch.Kind.Applies B a b c k → Branch.Kind.Controls ho h k :=
  Branch.classify ho hc h hr

/-- Exact homogeneous rank of the augmented tests in the invertible
branch. There are two real parameters precisely when the seven rows
lose rank at just one conjugate pair and that pair is balanced.
A complex harmonic amplitude gives all homogeneous variations. -/
theorem helmholtz_exact_symbol {x : R3} {G : Fin 3 → Null.germs x}
    {s : Invertible.Sheet G} (hs : Invertible.Valid s) : Wave.Sharp s :=
  Wave.sharp hs

/-- An actual competitor matching through order n ≥ 12 has a unique
complex amplitude for its next jet on the surviving pair. With no
such pair twelfth-order agreement gives global equality. -/
theorem helmholtz_invertible_alternatives {x : R3}
    (ho : IsOpen B) (hc : IsPreconnected B) (hx : x ∈ B)
    (h : Triple B a b c μ₁ μ₂ μ₃)
    {s : Invertible.Sheet (Line.input ho hx h)} (hs : Invertible.Valid s) :
    (Wave.Single s → Wave.Amplitudes ho hx h) ∧
    (¬ Wave.Single s → ∀ d e f, ∀ k : Triple B d e f μ₁ μ₂ μ₃,
      Invertible.Ordinary (Line.input ho hx k) → Line.Agree 12 a b c d e f x →
      Set.EqOn d a B ∧ Set.EqOn e b B ∧ Set.EqOn f c B) :=
  ⟨Wave.amplitudes_of_single ho hx h hs,
    fun hn _ _ _ k hk => Wave.unique ho hc hx h k hs hk hn⟩

/-- On the dense open ordinary locus of an ordered rank-two pair, one
of three coordinate choices gives a normalized analytic patch. -/
theorem helmholtz_recovery_atlas (ho : IsOpen B) (hc : IsPreconnected B)
    (h : Triple B a b c μ₁ μ₂ μ₃) (hr : pairRank B a b = 2) :
    Generic B fun x => ∃ k, Nonempty (Recovery.Cover k a b c μ₁ μ₂ μ₃ x) :=
  Recovery.atlas h ho hc hr

/-- In the injective third-order branch the two spatial second jets
(20 entries), four normalized label jets through degree four (60 entries),
and four third-profile coordinates determine the whole ordered triple.
The symbol test is required at just one seed of the first solution. -/
theorem helmholtz_recovery_global {x : R3} {d e f : Scalar} {k : Recovery.ChartType}
    (ho : IsOpen B) (hc : IsPreconnected B) (hx : x ∈ B)
    (h : Triple B a b c μ₁ μ₂ μ₃) (h' : Triple B d e f μ₁ μ₂ μ₃)
    (H : Recovery.Cover k a b c μ₁ μ₂ μ₃ x) (K : Recovery.Cover k d e f μ₁ μ₂ μ₃ x)
    (hi : Recovery.Injective H.model) (he : K.data = H.data) :
    Set.EqOn d a B ∧ Set.EqOn e b B ∧ Set.EqOn f c B :=
  Recovery.global_unique h h' ho hc hx H K hi he

/-- The rank-two pair has a dense open atlas on which a pointwise
zero of the determinant or either shape test persists as an identity. -/
theorem helmholtz_singular_atlas (ho : IsOpen B) (hc : IsPreconnected B)
    (h : Triple B a b c μ₁ μ₂ μ₃) (hr : pairRank B a b = 2) :
    Generic B (Singular.HasSeed a b c μ₁ μ₂ μ₃) :=
  Singular.atlas ho hc h hr

/-- At an ordinary point with singular Gram direction, either the three
modes share one angular function on parallel planes or concentric spheres,
or the same 84 coordinates give global uniqueness among ordinary charts.
The six analytic radial profiles obey the stated one-variable equations. -/
theorem helmholtz_singular_direction {x : R3} {k : Recovery.ChartType}
    (ho : IsOpen B) (hc : IsPreconnected B) (hx : x ∈ B)
    (h : Triple B a b c μ₁ μ₂ μ₃) (H : Recovery.Cover k a b c μ₁ μ₂ μ₃ x)
    (hr : Singular.Ordinary H.model) (hd : Line.evaluate x (Singular.det H.model) = 0) :
    Singular.singular H.model ∧
      (Singular.Profiles (Line.input ho hx h) μ₁ μ₂ μ₃ ∨ Singular.Determined B H) := by
  rw [←Singular.profiles_iff]
  exact Singular.alternatives ho hc hx h H hr hd

/-- Every such profile representation regular in its first two modes
gives a rank-two Helmholtz triple on an open ball around the seed. -/
theorem helmholtz_angular_converse {x : R3}
    (ha : AnalyticAt ℝ a x) (hb : AnalyticAt ℝ b x) (hc : AnalyticAt ℝ c x)
    (hr : regular a b x) (hd : μ₁ ≠ μ₂ ∧ μ₁ ≠ μ₃ ∧ μ₂ ≠ μ₃)
    (hf : Singular.Profiles ![Null.atPoint ha,Null.atPoint hb,Null.atPoint hc] μ₁ μ₂ μ₃) :
    ∃ ε > 0, Triple (Metric.ball x ε) a b c μ₁ μ₂ μ₃ ∧ pairRank (Metric.ball x ε) a b = 2 :=
  Singular.converse ha hb hc hr hd (Singular.profiles_iff.mpr hf)

/-- Both the repeated-root and the two-root tests apply on a dense open set. -/
theorem helmholtz_root_atlas (ho : IsOpen B) (hc : IsPreconnected B)
    (h : Triple B a b c μ₁ μ₂ μ₃) (hr : pairRank B a b = 2) :
    Generic B (Roots.HasSeed a b c μ₁ μ₂ μ₃) :=
  Roots.atlas ho hc h hr

/-- A hyperbolic Gram direction is always of finite type at ordinary points.
The same 84 real entries determine all three modes on the connected domain. -/
theorem helmholtz_hyperbolic {x : R3} {k : Recovery.ChartType}
    (ho : IsOpen B) (hc : IsPreconnected B) (hx : x ∈ B)
    (h : Triple B a b c μ₁ μ₂ μ₃) (H : Recovery.Cover k a b c μ₁ μ₂ μ₃ x)
    (hr : Roots.Ordinary H.model) (hd : Line.evaluate x (Singular.det H.model) < 0) :
    Roots.Determined B H :=
  Roots.hyperbolic ho hc hx h H hr hd

/-- The only additional obstruction to finite determination in the two-root
case is a positive definite direction with vanishing drift and a defective
complex tangential form. -/
theorem helmholtz_root_alternatives {x : R3} {k : Recovery.ChartType}
    (ho : IsOpen B) (hc : IsPreconnected B) (hx : x ∈ B)
    (h : Triple B a b c μ₁ μ₂ μ₃) (H : Recovery.Cover k a b c μ₁ μ₂ μ₃ x)
    (hr : Roots.Ordinary H.model) :
    (Singular.singular H.model ∧ Singular.Profiles (Line.input ho hx h) μ₁ μ₂ μ₃) ∨
    (0 < Line.evaluate x (Singular.det H.model) ∧ Roots.Resonance H.model) ∨
    Roots.Determined B H :=
  Roots.alternatives ho hc hx h H hr

/-- Characteristic root, shear, drift and exactness tests are simultaneously
stable on a dense open set in the rank-two charts. -/
theorem helmholtz_elliptic_atlas (ho : IsOpen B) (hc : IsPreconnected B)
    (h : Triple B a b c μ₁ μ₂ μ₃) (hr : pairRank B a b = 2) :
    Generic B (Elliptic.HasSeed a b c μ₁ μ₂ μ₃) :=
  Elliptic.atlas ho hc h hr

/-- If the mixed symbol degenerates at a conjugate pair of roots,
the differentiated Codazzi relation still gives global determination by
the same record unless the rescaled characteristic is closed. -/
theorem helmholtz_elliptic_direction {x : R3} {k : Recovery.ChartType}
    (ho : IsOpen B) (hc : IsPreconnected B) (hx : x ∈ B)
    (h : Triple B a b c μ₁ μ₂ μ₃) (H : Recovery.Cover k a b c μ₁ μ₂ μ₃ x)
    (hr : Elliptic.Ordinary H.model) :
    (Singular.singular H.model ∧ Singular.Profiles (Line.input ho hx h) μ₁ μ₂ μ₃) ∨
    (0 < Line.evaluate x (Singular.det H.model) ∧ Elliptic.ExactField H.model) ∨
    Elliptic.Determined B H :=
  Elliptic.alternatives ho hc hx h H hr

/-- A basic real analytic eigenmode over a regular complex unit potential
is precisely the real part of a holomorphic profile solving the scalar ODE.
The forcing is zero except possibly for the harmonic mode. -/
theorem helmholtz_unit_profile {x : R3} {u : Elliptic.Q x} {d : ℂ → ℂ}
    {f : Null.germs x} (hr : Elliptic.Regular u) (hd : Elliptic.Drift u d) :
    Umbilic.walk (Elliptic.transverse u) f = 0 ∧ Line.Eigen μ₁ f ↔
    Elliptic.Represents u d μ₁ f :=
  hr.mode hd

/-- Every regular triple in the unit-potential family gives a genuine
local rank-two triple. The Gram direction is definite at the marked point. -/
theorem helmholtz_unit_converse {x : R3} {u : Elliptic.Q x}
    (ha : AnalyticAt ℝ a x) (hb : AnalyticAt ℝ b x) (hc : AnalyticAt ℝ c x)
    (hr : regular a b x) (hd : μ₁ ≠ μ₂ ∧ μ₁ ≠ μ₃ ∧ μ₂ ≠ μ₃)
    (hf : Elliptic.Profiles u ![Null.atPoint ha,Null.atPoint hb,Null.atPoint hc] μ₁ μ₂ μ₃) :
    0 < Elliptic.gramDet (Heat.Helmholtz.first a b x) ∧
    ∃ ε > 0, Triple (Metric.ball x ε) a b c μ₁ μ₂ μ₃ ∧ pairRank (Metric.ball x ε) a b = 2 :=
  Elliptic.converse ha hb hc hr hd hf

/-- The ordinary alternatives apply on a dense open set also when there
is a constant mode or a dependent pair, provided the selected pair has
generic Gram rank two. -/
theorem helmholtz_rank_two_alternatives (ho : IsOpen B) (hc : IsPreconnected B)
    (h : Triple B a b c μ₁ μ₂ μ₃) (hr : pairRank B a b = 2) :
    Generic B (fun x => ∃ hx : x ∈ B, ∃ k, ∃ H : Recovery.Cover k a b c μ₁ μ₂ μ₃ x,
      Elliptic.Ordinary H.model ∧ Elliptic.Classified ho hx h H) :=
  Elliptic.dense ho hc h hr

/-- Class four has two explicit profile families and a finite determination
alternative. In the latter case, for the same ordered eigenvalues, the 84
real entries determine all three modes globally among ordinary competitors. -/
theorem helmholtz_class_four (ho : IsOpen B) (hc : IsPreconnected B)
    (h : Triple B a b c μ₁ μ₂ μ₃) (hr : RankCase B a b c 2) :
    Generic B (fun x => ∃ hx : x ∈ B, ∃ k, ∃ H : Recovery.Cover k a b c μ₁ μ₂ μ₃ x,
      Elliptic.Ordinary H.model ∧ Elliptic.Classified ho hx h H) :=
  Elliptic.dense ho hc h ((active_rank h ho hc hr.2.1.1).trans hr.2.2)

/-- The intrinsic potential equations with regular labels and genuinely
varying transverse speed are equivalent to three explicit geometries.
These are a real unit coordinate plus a holomorphic function on a null
line, complex line distance, and the simple envelope of a holomorphic
null curve. All three implications back to the equations hold. -/
theorem helmholtz_unit_geometry {x : R3} {u : Elliptic.Q x} :
    Elliptic.Regular u ↔
      IsUnit (Elliptic.transverse u ⬝ᵥ Elliptic.transverse u) ∧
      IsUnit (Umbilic.walk (Elliptic.transverse u) (Umbilic.speed u.im)) ∧
      (Elliptic.HarmonicNormal u ∨ (IsUnit u ∧ Elliptic.Cylinder u) ∨
        (IsUnit u ∧ Elliptic.SphericalNormal u)) :=
  Elliptic.geometry_iff

/-- The exceptional complex branch from the class-four recovery test
uses only the harmonic and spherical families. -/
theorem helmholtz_repeated_geometry {x : R3} {u : Elliptic.Q x} (h : Elliptic.Regular u) :
    Elliptic.Repeated u ↔ Elliptic.HarmonicNormal u ∨
      IsUnit u ∧ Elliptic.SphericalNormal u :=
  Elliptic.repeated_iff h

/-- On the injective Class 4 branch one rational vector field with integer coefficients for each
orientation works on every marked patch. All three eigenvalues, the twenty
spatial coordinates, sixty label coordinates and four profile coordinates are
included in the state. The equations are identities of analytic germs. -/
theorem helmholtz_rational_field (k : Recovery.ChartType) :
    Fintype.card Rational.Index = 87 ∧
    ∃ L : Rational.System87, ∀ R : Rational.Record k,
      Recovery.Injective R.cover.model → Rational.Solves L R :=
  ⟨Rational.index_card, Rational.uniform_gate k⟩

/-- On any collection of ordinary charts, rational recovery of the third spatial
jets alone implies rational recovery of derivatives of all state coordinates. -/
theorem helmholtz_rational_closure {Ω : Type*} {p : Ω → R3} (H : Rational.Family p)
    (ha : Rational.Jet (Rational.state H) 3 H.X.a)
    (hb : Rational.Jet (Rational.state H) 3 H.X.b) :
    Rational.Closed H :=
  Rational.closed_of_third ha hb

/-- The four ordinary tests for the finite branch of Class 4 each have one
rational first-order system, with no additional algebraic coordinates for the
characteristic roots or null rays. -/
theorem helmholtz_rational_four (k : Recovery.ChartType) :
    ∃ L : Fin 4 → Rational.System87, ∀ R : Rational.Record k, ∀ i,
      Rational.Test R.cover.model i → Rational.Solves (L i) R :=
  Rational.uniform_four k

/-- The finite branch is covered by the four rational tests outside the angular
and unit-potential alternatives, with global determination by the marked data. -/
theorem helmholtz_rational_atlas (h : Triple B a b c μ₁ μ₂ μ₃) (ho : IsOpen B)
    (hc : IsPreconnected B) (hr : pairRank B a b = 2) :
    Generic B (fun o => ∃ hp : o ∈ B, ∃ k, ∃ H : Recovery.Cover k a b c μ₁ μ₂ μ₃ o,
      Elliptic.Ordinary H.model ∧ Rational.Classified ho hp h H) :=
  Rational.dense ho hc h hr

/-- A point of a finitely generated commutative ring with three commuting
derivations has a unique analytic realization at any spatial center. -/
theorem commuting_analytic_realization {I A : Type*} [Fintype I] [CommRing A]
    {s : I → A} (h : Rational.Realize.Generates s) (E : Rational.Realize.Space A) (o : R3) :
    ∃! φ : A →+* Null.germs o, Rational.Realize.Horizontal E o φ :=
  h.realize E o

/-- A finite test for each ordinary rational system. It is necessary on its
stratum and sufficient for a unique analytic solution of the coordinate
equations preserving all polynomial identities of that stratum. -/
theorem helmholtz_rational_criterion (k : Recovery.ChartType) (i : Fin 4) :
    ∃ L : Rational.System87, ∃ P : Finset (Rational.Poly Rational.Realize.Ext),
      (∀ R : Rational.Record k, Rational.Test R.cover.model i →
        ∀ q ∈ P, Rational.applyAt (Rational.Realize.extend L (Rational.Realize.values R)) q = 0) ∧
      ∀ o y, (∀ q ∈ P, Rational.applyAt (Rational.Realize.extend L y) q = 0) ↔
        ∃! t : Rational.Index → Null.germs o, Rational.Realize.Solution L o y t ∧
          Rational.Realize.Preserves L (Rational.Realize.atlas k i) t :=
  Rational.Realize.local_criterion k i

/-- At a mark of distinct eigenvalues the finite tests in 87 real coordinates recover
the entire analytic coordinate germ of a rank-two Helmholtz triple on a ball.
The parameter domains can overlap. The field and polynomials are existential. -/
theorem helmholtz_rational_charts (k : Recovery.ChartType) (i : Fin 4) :
    ∃ L : Rational.System87, ∃ Q : Finset (Rational.Poly Rational.Index),
      (∀ R : Rational.Record k, Rational.Test R.cover.model i →
        Rational.Realize.Admissible L Q (Rational.Realize.values R)) ∧
      ∀ o y, Rational.Realize.Distinct y → (Rational.Realize.Admissible L Q y ↔
        ∃! t : Rational.Index → Null.germs o, Rational.Realize.Solution L o y t ∧
          Rational.Realize.Preserves L (Rational.Realize.atlas k i) t ∧
          Rational.Realize.Local k y o t) :=
  Rational.Realize.local_triples k i

/-- The seven-row test with zero homogeneous kernel yields one universal
rational system and a finite semialgebraic initial set. Each admitted state
produces an actual class-five triple on a ball. The 510 entries are the three
eigenvalues and three square arrays of spatial derivatives through order twelve. -/
theorem helmholtz_seven_row_realization :
    Fintype.card (Rational.Ray.Coordinate 12) = 510 ∧
    Rational.Ray.Checked Rational.Ray.atlas (Rational.Ray.gate 12) (Rational.Ray.Local 12) :=
  ⟨(Rational.Ray.coordinate_card 12).trans (by decide),Rational.Ray.full_rank⟩

/-- An ordinary point with decisive seven rows anywhere on a connected domain
places a dense open set of points in the rational reconstruction. -/
theorem helmholtz_seven_row_atlas {x : R3}
    (ho : IsOpen B) (hc : IsPreconnected B) (h : Triple B a b c μ₁ μ₂ μ₃)
    (hr : RankCase B a b c 3) (hx : x ∈ B)
    (hd : Conic.Decisive (Line.input ho hx h)) :
    Generic B (Rational.Ray.Covered ho h) :=
  Rational.Ray.coverage ho hc h hr hx hd

/-- Every moving rank-one class-five triple is generated locally by the
510-coordinate system at a dense open set of marks. -/
theorem helmholtz_moving_realization {x : R3}
    (ho : IsOpen B) (hc : IsPreconnected B) (h : Triple B a b c μ₁ μ₂ μ₃)
    (hr : RankCase B a b c 3) (hx : x ∈ B) (hm : Umbilic.MovingAt a b c x) :
    Generic B (Rational.Ray.Covered ho h) :=
  Rational.Ray.moving ho hc h hr hx hm

/-- Invertible Hessian charts outside the unique balanced pair have a finite
polynomial realization test. The 510 Cartesian coordinates are augmented by the
complex values of at most six marked roots. Each admitted state determines an
analytic solution of the rational system and a class-five triple on a ball. -/
theorem helmholtz_invertible_realization (t : Rational.Ray.Pattern) :
    Fintype.card (Rational.Ray.Extended t) ≤ 522 ∧
    Rational.Ray.Checked (Rational.Ray.chart t)
      (Rational.Ray.testExtended t) (Rational.Ray.localExtended t) := by
  refine ⟨?_,Rational.Ray.regular_chart t⟩
  change Fintype.card (Rational.Ray.Coordinate 12 ⊕ (Fin t.1.val × Bool)) ≤ 522
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_bool,helmholtz_seven_row_realization.1]
  omega

/-- Every ordinary invertible seed with no unique balanced pair occurs in at
least one such finite stratum, including repeated roots of the bend polynomial. -/
theorem helmholtz_invertible_cover (q : Rational.Ray.Seed)
    (L : Heat.Helmholtz.Invertible.Sheet q.wave)
    (hs : Heat.Helmholtz.Invertible.Valid L) (hk : ¬ Wave.Single L) :
    ∃ t, ∃ r : Rational.Ray.RegularSeed t, r.seed = q :=
  Rational.Ray.regular_cover q L hs hk

/-- For a quasilinear differential ring generated by finitely many coordinates
and their derivatives along one axis, a factorial bound along that axis is
necessary and sufficient for unique analytic realization in three variables. -/
theorem quasilinear_analytic_realization {A I : Type*} [CommRing A] [Fintype I]
    {E : Rational.Realize.Space A} {l : Fin 3} {s : I → A}
    (h : Rational.Cauchy.Law E l s)
    (hg : Rational.Realize.Generates (Rational.Cauchy.axial E l s)) (o : R3) :
    Rational.Cauchy.Admissible E l s ↔
      ∃! φ : A →+* Null.germs o, Rational.Realize.Horizontal E o φ :=
  h.criterion hg o

/-- A finite selection of coordinate axes and modes covers every remaining
ordinary invertible chart. Two scalar directional derivatives of order thirteen
supply the controls for the rational first-order system. -/
theorem helmholtz_two_control_cover (q : Rational.Ray.Seed)
    (L : Heat.Helmholtz.Invertible.Sheet q.wave)
    (hs : Heat.Helmholtz.Invertible.Valid L) (hk : Wave.Single L) :
    ∃ t R, ∃ r : Rational.Ray.PairSeed t R, r.seed = q :=
  Rational.Ray.pair_cover q L hs hk

theorem helmholtz_two_control_rule (t : Rational.Ray.Pattern) (R : Rational.Ray.Readout) :
    Rational.Ray.Systematic (Rational.Ray.pairState t R)
      (Rational.Ray.pairControls t R) R.along :=
  Rational.Ray.pair_rule t R

/-- A compatible line table with the axial factorial bound and the ordinary
polynomial guard gives one compatible spatial germ map. It realizes a genuine
class-five triple on a ball. Every marked ordinary solution supplies such a table. -/
theorem helmholtz_two_control_realization (t : Rational.Ray.Pattern) (R : Rational.Ray.Readout) :
    ∃ L, ∃ h : Rational.Ray.Records L (Rational.Ray.pairState t R)
      (Rational.Ray.pairControls t R) R.along,
      Rational.Ray.CheckedLine h.quasi (Rational.Ray.pairTest t) (Rational.Ray.pairLocal t) :=
  Rational.Ray.pair_realization t R

/-- Over a characteristic-zero domain with one derivation, any family of
integer differential polynomial equations in finitely many unknowns has the
same solutions as a finite subfamily. -/
theorem ordinary_differential_basis {A K : Type*} [CommRing A] [IsDomain A]
    [CharZero A] [Fintype K] (D : Rational.ODEBasis.Derivative A)
    (S : Set (Rational.Poly (K × ℕ))) :
    ∃ P : Finset S, ∀ y : K → A,
      (∀ q ∈ P, Rational.applyAt (Rational.ODEBasis.derivatives D y) q.val = 0) ↔
      ∀ q ∈ S, Rational.applyAt (Rational.ODEBasis.derivatives D y) q = 0 :=
  Rational.ODEBasis.finite_basis D S

/-- Finite differential polynomial equations on analytic functions of one
variable and a single polynomial inequality on initial derivatives suffice for
the unique spatial reconstruction of each surviving-pair chart. -/
theorem helmholtz_finite_line_tests (t : Rational.Ray.Pattern) (R : Rational.Ray.Readout) :
    ∃ L, ∃ h : Rational.Ray.Records L (Rational.Ray.pairState t R)
      (Rational.Ray.pairControls t R) R.along,
      Rational.Ray.FiniteLine h.quasi (Rational.Ray.pairTest t) (Rational.Ray.pairLocal t) := by
  obtain ⟨L,h,hc⟩ := helmholtz_two_control_realization t R
  exact ⟨L,h,hc.finite⟩

/-- A finite polynomial ordinary differential system with arbitrary prescribed
analytic inputs has a unique analytic line germ through every initial state. -/
theorem driven_polynomial_ode {J I : Type} [Fintype J] [Fintype I]
    (P : J → Rational.Poly (J ⊕ I)) (y : J → ℝ) {l : Fin 3}
    {g : I → Null.germs 0} (hg : ∀ k, Rational.Ray.Univariate l (g k)) :
    ∃! z, Rational.Driven.Solves P l y g z :=
  Rational.Driven.solve P y hg

/-- At a single balanced root pair the line data reduce to the marked
finite state and two analytic scalar controls. A driven ordinary differential
system recovers the entire line tuple uniquely. Finite differential tests and
an initial polynomial inequality then decide spatial realization. -/
theorem helmholtz_two_inputs (t : Rational.Ray.Pattern) (R : Rational.Ray.Readout) :
    ∃ L, ∃ h : Rational.Ray.Records L (Rational.Ray.pairState t R)
      (Rational.Ray.pairControls t R) R.along,
      Rational.Drive.TwoInputs h (Rational.Ray.pairTest t) (Rational.Ray.pairLocal t) := by
  obtain ⟨L,h,hc⟩ := helmholtz_finite_line_tests t R
  exact ⟨L,h,Rational.Drive.two_inputs (hL:=h) hc⟩

/-- Fixed rank-one direction admits three finite rational charts. The state
has five spectral and shear constants, the 35 Cartesian derivatives through
order four, seven profile entries through order six, two real slots for a
complex mark and one second-mode value forced by the other coordinates.
Every accepted state reconstructs an ordinary triple on a ball. -/
theorem helmholtz_fixed_realization :
    Fintype.card Rational.Stiff.Slot = 50 ∧
    ∀ b, Rational.Ray.Checked (Rational.Stiff.atlas b) Rational.Stiff.guard
      Rational.Stiff.Rebuilt :=
  ⟨Rational.Stiff.card,Rational.Stiff.full⟩

/-- The globally fixed singular direction is covered on dense open sets by
these finite rational charts, in both orientations of the scalar profile. -/
theorem helmholtz_fixed_cover (ho : IsOpen B) (hc : IsPreconnected B)
    (ht : Triple B a b c μ₁ μ₂ μ₃) (hr : RankCase B a b c 3)
    (hf : Heat.Helmholtz.Branch.SingularFixed B a b) :
    Rational.Stiff.Covered B a b c μ₁ μ₂ μ₃ ∨ Rational.Stiff.Covered B b a c μ₂ μ₁ μ₃ :=
  Rational.Stiff.coverage ho hc ht hr hf

/-- After all compatibility constraints, the single balanced pair has a
finite atlas with zero or two arbitrary analytic inputs. A finite set of
integer polynomials in the initial state cuts out the free locus. There
the inputs have only open guards on values and first derivatives. Outside
it a finite list of promoted derivative tests suffices at ordinary points.
The two inputs are traces of actual Cartesian derivatives of a mode. -/
theorem helmholtz_zero_or_two (t : Rational.Ray.Pattern) (R : Rational.Ray.Readout) :
    ∃ F Z, Rational.Fibre.Atlas t R F Z :=
  Rational.Fibre.atlas t R

/-- One finite collection of line constructions works for all triples and
all real eigenvalues. Every accepted seed realizes a genuine local triple.
The three Hessian types are disjoint and each admits dense open coverage
on the original connected domain. -/
theorem helmholtz_class_five_generation :
    ∃ F Z, Rational.Fibre.Systems F Z ∧
      ∀ {B : Set R3} {a b c : Scalar} {μ ν σ : ℝ}, ∀ ho : IsOpen B,
        IsPreconnected B → ∀ ht : Triple B a b c μ ν σ, RankCase B a b c 3 →
          (∃! k, Heat.Helmholtz.Branch.Kind.Applies B a b c k) ∧
            ∀ k, Heat.Helmholtz.Branch.Kind.Applies B a b c k →
              Rational.Fibre.Generated Z ho ht k := by
  obtain ⟨F,Z,h⟩ := Rational.Fibre.systems
  exact ⟨F,Z,h,fun ho hc ht hr => h.classify ho hc ht hr⟩

/-- A general line construction for analytic systems in three dimensions.
The state has rational first derivatives in itself and at most n designated
axial derivatives. Every finite-valued family of axial data is generated on a
dense open set by finitely many charts. In each chart the only restrictions
on the input functions are analyticity and open guards at their initial values.
The state constants satisfy finitely many integer polynomial conditions. -/
theorem rational_line_inputs {Ω K : Type} [Fintype K] {p : Ω → R3}
    {s : K → Rational.Batch p} {l : Fin 3} {n : ℕ} {b : Fin n → K}
    (h : Rational.Parametric.Determined s l b) :
    ∃ L : Finset (Rational.Parametric.Chart s l n),
      (∀ C ∈ L, C.count ≤ n ∧ ∀ o y c,
        C.Accepts y c ↔ ∃! φ : C.Map o, C.Solves y c φ) ∧
      ∀ T, (∀ o, (T o).Finite) → ∃ U, IsOpen U ∧ Dense U ∧
        ∀ o ∈ U, Rational.Parametric.Generates L T o := by
  obtain ⟨_,L,hL⟩ := Rational.Parametric.atlas h
  exact ⟨L,fun C _ => ⟨C.bound,C.unique⟩,hL.generates⟩

/-- For a constant third mode and a nonzero shear with transnormal
speed, fourth spatial jets suffice as state. At order five there are
at most four independent variations. Eleven line directions and finitely
many charts recover the pair on a dense open set. Every accepted choice
of at most four analytic functions yields a genuine local rank-three
triple. Only initial values enter the rational nonvanishing test. -/
theorem helmholtz_constant_transnormal :
    ∃ P L, Rational.BiWave.Charts P L ∧
      ∀ {B : Set R3} {a b c : Scalar} {μ ν σ d t : ℝ},
        IsOpen B → IsPreconnected B → Triple B a b c μ ν σ → pairRank B a b = 3 →
        (∀ x ∈ B, c x = d) → t ≠ 0 →
        ¬ Active B (Fiber.Envelope.shear a b t) (speedSq (Fiber.Envelope.shear a b t)) →
          Generic B (Rational.BiWave.Recovers P L a b μ ν σ d t) := by
  obtain ⟨P,L,h⟩ := Rational.BiWave.charts
  exact ⟨P,L,h,fun ho hc ht hr hz hk hd => h.cover ho hc ht hr hz hk hd⟩

/-- The independent-speed branch of the constant third mode. Suppose the
squared speed of a fixed shear is constant along each local fibre and
somewhere varies independently of the shear. A third-order state then
has at most eight free inputs at order four. The charts reconstruct
every such pair on a dense open set and every accepted input gives
a local rank-three triple with a two-variable speed profile. -/
theorem helmholtz_constant_independent :
    ∃ P L, Rational.MixedWave.Charts P L ∧
      ∀ {B : Set R3} {a b c : Scalar} {μ ν σ d t : ℝ},
        IsOpen B → IsPreconnected B → Triple B a b c μ ν σ → pairRank B a b = 3 →
        (∀ x ∈ B, c x = d) →
        Rational.MixedWave.Stationary B (Fiber.Envelope.shear a b t) b →
        Active B (Fiber.Envelope.shear a b t) (speedSq (Fiber.Envelope.shear a b t)) →
          Generic B (Rational.MixedWave.Recovers P L a b μ ν σ d t) := by
  obtain ⟨P,L,h⟩ := Rational.MixedWave.charts
  exact ⟨P,L,h,fun ho hc ht hr hz hk hd => h.cover ho hc ht hr hz hk hd⟩

/-- In the remaining constant-mode branch the Gram normal is invertible
or has moving rank one. At spatial order six the torsion determinant
and its reduced Laplacian impose eight independent real conditions on
the two harmonic tensors. A finite family of charts with at most
eighteen free analytic inputs covers a dense open set. -/
theorem helmholtz_constant_general :
    ∃ P L, Rational.WideWave.Charts P L ∧
      ∀ {B : Set R3} {a b c : Scalar} {μ ν σ d : ℝ},
        IsOpen B → IsPreconnected B → Triple B a b c μ ν σ → pairRank B a b = 3 →
        (∀ x ∈ B, c x = d) → ¬ Rational.WideWave.Fixed B a b →
          Generic B (Rational.WideWave.Recovers P L a b μ ν σ d) := by
  obtain ⟨P,L,h⟩ := Rational.WideWave.charts
  exact ⟨P,L,h,fun ho hc ht hr hz hf => h.cover ho hc ht hr hz hf⟩

/-- On arbitrary connected open domains a dependent pair descends to
two global distance profiles. Disconnected slices are permitted. -/
theorem helmholtz_dependent_domain (ho : IsOpen B) (hc : IsPreconnected B) (hn : B.Nonempty)
    (hd : μ₁ ≠ μ₂ ∧ μ₁ ≠ μ₃ ∧ μ₂ ≠ μ₃) (hv : Varying B a b c) :
    Triple B a b c μ₁ μ₂ μ₃ ∧ ¬ Active B a b ↔
      ∃ A F G, PairNormal B a b c μ₁ μ₂ μ₃ A 0 F G :=
  dependent_domain_iff ho hc hn hd hv

/-- With the third mode constant, the rank-three branch in which the
first eigenfunction is transnormal has an exact global description.
Choose a distance profile with nonzero derivative and a transverse
second eigenfunction whose Gram variation spans two directions. -/
theorem helmholtz_constant_distance {d : ℝ} (ho : IsOpen B) (hc : IsPreconnected B)
    (hn : B.Nonempty) (hs : μ₁ ≠ μ₂ ∧ μ₁ ≠ μ₃ ∧ μ₂ ≠ μ₃) (hz : ∀ x ∈ B, c x = d) :
    Triple B a b c μ₁ μ₂ μ₃ ∧ pairRank B a b = 3 ∧ ¬ Active B a (speedSq a) ↔
      μ₃*d = 0 ∧ ∃ A F, DistancePair B a b μ₁ μ₂ A F :=
  distance_pair_iff ho hc hn hs hz

/-- All rank-three triples with a constant third mode are obtained from
one atlas. The fixed normal, when present, determines a unique shear or
the reversed orientation. The distance branch is global. All other
branches recover the triple on a dense open set from at most four,
eight or eighteen analytic functions of one variable. -/
theorem helmholtz_constant_generation :
    ∃ L, Rational.ConstantMode.Verified L ∧
      ∀ {B : Set R3} {a b c : Scalar} {μ ν σ d : ℝ},
        IsOpen B → IsPreconnected B → Triple B a b c μ ν σ → pairRank B a b = 3 →
        (∀ x ∈ B, c x = d) →
          (∃! k, Rational.ConstantMode.Case.Applies B a b k) ∧
          ∀ k, Rational.ConstantMode.Case.Applies B a b k →
            Rational.ConstantMode.Generated L B a b μ ν σ d k := by
  obtain ⟨L,h⟩ := Rational.ConstantMode.atlas
  exact ⟨L,h,fun ho hc ht hr hz => h.classify ho hc ht hr hz⟩

open Heat.Helmholtz.Rational.Reduced in
/-- At rank two the finite ordinary branch takes 83 real entries for
a zero third mode, 84 for a constant mode, and 85 for a dependent pair
consisting of the first and third modes. Every system has a finite
polynomial compatibility test, local realization on a ball and global
uniqueness among ordinary triples in the indicated class. -/
theorem helmholtz_reduced_charts :
    (∀ k, Fintype.card (Slot .zero) = 83 ∧ Fintype.card (Slot .fixed) = 84 ∧
      Fintype.card (Slot (dependent k)) = 85) ∧
    ∃ L : Library, ∀ {B : Set R3} {a b c : Scalar} {μ ν σ : ℝ}
      (ho : IsOpen B) (_hc : IsPreconnected B) (ht : Triple B a b c μ ν σ),
      pairRank B a b = 2 →
      let covered := fun j : Recovery.ChartType → Kind =>
        Generic B (fun o => ∃ hp : o ∈ B, ∃ k, ∃ P : Recovery.Cover k a b c μ ν σ o,
          Elliptic.Ordinary P.model ∧ Classified L (j k) ho hp ht P)
      ((∀ x ∈ B, c x = 0) → covered (fun _ => .zero)) ∧
      (Constant B c → covered (fun _ => .fixed)) ∧
      (¬ Active B a c → covered dependent) := by
  obtain ⟨L⟩ := library
  refine ⟨dimensions,L,?_⟩
  intro B a b c μ ν σ ho hc ht hr
  exact ⟨fun h => Rational.Reduced.dense L _ ho hc ht hr (fun _ => h),
    fun h => Rational.Reduced.dense L _ ho hc ht hr (fun _ => h),
    fun h => Rational.Reduced.dense L _ ho hc ht hr (fun k => (dependent_on k).mpr h)⟩

/-- Ordinary marks can be chosen away from the centre of the target
Euclidean ball. A single finite route to its centre can be fixed for
all input triples. On any such route, the final Taylor growth tests
and strict positivity of the squared minors are exact. -/
theorem helmholtz_route {o p : R3} {R : ℝ} (ho : o ∈ ball p R) :
    Nonempty (Taylor.Route (ball p R) o p) ∧
    ∀ (D : Taylor.Route (ball p R) o p) {B : Set R3} {a b c : Scalar} {μ ν σ : ℝ}
      {P Q T : Taylor.Jets}, IsOpen B → o ∈ B → Triple B a b c μ ν σ →
      HasFPowerSeriesAt a P o → HasFPowerSeriesAt b Q o → HasFPowerSeriesAt c T o →
      (Taylor.Extends (ball p R) o a b c μ ν σ ↔ D.Test P Q T) :=
  ⟨Taylor.route (open_ball _ _) (preconnected_ball _ _) ho _ (mem_ball ho.1),
    fun D {_ _ _ _ _ _ _ _ _ _} hb hp ht ha hd he => Taylor.route_iff D ho hb hp ht ha hd he⟩

/-- On every connected open domain, finite chains of Taylor expansions
must continue on all interior balls and agree in value where they meet.
Together with the strict rank test this is necessary and sufficient.
The three pair ranks, generic rank and class are preserved globally. -/
theorem helmholtz_continuation {U : Set R3} {o : R3} {P Q T : Taylor.Jets}
    (hu : IsOpen U) (hc : IsPreconnected U) (ho : o ∈ U)
    (hb : IsOpen B) (hB : IsPreconnected B) (hp : o ∈ B) (h : Triple B a b c μ₁ μ₂ μ₃)
    (ha : HasFPowerSeriesAt a P o) (hd : HasFPowerSeriesAt b Q o) (he : HasFPowerSeriesAt c T o) :
    (Taylor.Extends U o a b c μ₁ μ₂ μ₃ ↔ Taylor.DomainTest U o P Q T) ∧
    ∀ A D E, Triple U A D E μ₁ μ₂ μ₃ → Taylor.Matches o a b c A D E →
      pairRank U A D = pairRank B a b ∧ pairRank U D E = pairRank B b c ∧
      pairRank U E A = pairRank B c a ∧ genericRank U A D E = genericRank B a b c ∧
      ∀ i, Belongs U A D E i ↔ Belongs B a b c i :=
  ⟨Taylor.domain_iff hu hc ho hb hp h ha hd he,fun _ _ _ ht =>
    Taylor.same_class ⟨hu,hc,ho⟩ ⟨hb,hB,hp⟩ ht h⟩

open Heat.Helmholtz.Witness.Cylinder in
/-- The four-exponential cylinder has a fixed singular Hessian direction.
The displayed pointwise exclusions are exactly the rank-two domain test. -/
theorem helmholtz_cylinder_witness (ho : IsOpen B) (hc : IsPreconnected B) (hu : B.Nonempty) :
    (Witness.Five B A Witness.Cylinder.B C 1 4 2 ↔
      ∀ p ∈ B, Y p ≠ Z p ∨ (Witness.Cylinder.L p ≠ 0 ∧ X p ≠ Y p)) ∧
    Heat.Helmholtz.Branch.SingularFixed B A Witness.Cylinder.B ∧
    (∀ p, gram A Witness.Cylinder.B p 0 = Witness.Cylinder.B p - 2) ∧
    ∃ p R, 0 < R ∧ ball p R ⊆ B ∧ Witness.Five (ball p R) A Witness.Cylinder.B C 1 4 2 := by
  refine ⟨?_,fixed B,fixed_entry,family.balls ho hu⟩
  rw [family.iff ho hc hu]
  exact forall_congr' fun p => forall_congr' fun _ => regular_iff p

open Heat.Helmholtz.Witness.Drift Real in
/-- On the complement of the two families of vertical lines the product
has zero drift, invertible graph Hessian and two-dimensional Gram variation. -/
theorem helmholtz_drift_witness (ho : IsOpen B) (hc : IsPreconnected B) (hu : B.Nonempty) :
    (Witness.Five B A Witness.Drift.B C (-1) 2 1 ↔
      ∀ p ∈ B, (sin (p 0) ≠ 0 ∨ sin (p 1) ≠ 0) ∧ (cos (p 0) ≠ 0 ∨ cos (p 1) ≠ 0)) ∧
    Heat.Helmholtz.Branch.HasInverse B A Witness.Drift.B C ∧
    (∀ p, 1 * C p - (-1) * A p * Witness.Drift.B p - 2 * Witness.Drift.B p * A p = 0) ∧
    ∃ p R, 0 < R ∧ ball p R ⊆ B ∧ Witness.Five (ball p R) A Witness.Drift.B C (-1) 2 1 := by
  refine ⟨?_,branch hu,drift_zero,family.balls ho hu⟩
  rw [family.iff ho hc hu]
  exact forall_congr' fun p => forall_congr' fun _ => regular_iff p

open Heat.Helmholtz.Witness in
/-- For the cubic graphs with four arbitrary real coefficients, the first
exceptional locus gives rank one, the second gives rank two, and all other
parameters give rank three. Every case is realized on balls in any open set. -/
theorem helmholtz_cubic_witness (d : Power.Coeff)
    (ho : IsOpen B) (hc : IsPreconnected B) (hu : B.Nonempty) :
    let X := Power.A
    let Y := Power.Third.second d
    let Z := Power.C 2 (Power.Third.F d)
    (Triple B X Y Z 1 4 9 ↔ ∀ p ∈ B, regular X Y p) ∧
    (Power.Third.flat d → pairRank B X Y = 1) ∧
    (Power.Third.reduced d → pairRank B X Y = 2) ∧
    (Power.Third.admissible d → pairRank B X Y = 3) ∧
    (Triple B X Y Z 1 4 9 → Belongs B X Y Z (Power.Third.kind d) ∧
      Heat.Helmholtz.Branch.HasInverse B X Y Z ∧ Hol.Cube.NoQuadric B X Y Z) ∧
    ∃ p R, 0 < R ∧ ball p R ⊆ B ∧ Triple (ball p R) X Y Z 1 4 9 ∧
      Belongs (ball p R) X Y Z (Power.Third.kind d) := by
  refine ⟨Power.Third.domain d,fun h => Power.Third.flat_rank d h B,
    fun h => Power.Third.reduced_rank d h ho hu,
    fun h => (Power.Third.complete d h).1.rank ho hu,?_,Power.Third.balls d ho hu⟩
  intro ht
  obtain ⟨p,hp⟩ := hu
  have hr := (Power.Third.domain d).mp ht
  have hd := Power.Third.profile d
  exact ⟨Power.Third.classify d ho hc ⟨p,hp⟩ hr,hd.branch ⟨p,hp⟩,hd.nonquadric ho hp (hr p hp)⟩

open Heat.Helmholtz.Witness in
/-- All four parameters of the quintic family are free. On every regular
restriction its rank is three, its graph Hessian is invertible, and
its image is contained in no affine quadric. -/
theorem helmholtz_quintic_witness (d : Power.Coeff)
    (ho : IsOpen B) (hc : IsPreconnected B) (hu : B.Nonempty) :
    let X := Power.A
    let Y := Power.B 4 (Power.Fifth.F d)
    let Z := Power.C 4 (Power.Fifth.F d)
    pairRank B X Y = 3 ∧
    (Five B X Y Z 1 16 25 ↔ ∀ p ∈ B, regular X Y p) ∧
    Heat.Helmholtz.Branch.HasInverse B X Y Z ∧
    Hol.Cube.NoQuadric B X Y Z ∧
    ∃ p R, 0 < R ∧ ball p R ⊆ B ∧ Five (ball p R) X Y Z 1 16 25 := by
  obtain ⟨hf,hq⟩ := Power.Fifth.complete d
  obtain ⟨p,hp,hw⟩ := hf.varies ho hu
  exact ⟨hf.rank ho hu,hf.iff ho hc hu,(hq B hu).1,
    (hq B hu).2 ho ⟨p,hp,first_regular (wedge_first hw)⟩,hf.balls ho hu⟩

open Heat.Helmholtz.Witness in
/-- Moving rank-one distance cones realize Class 5 on a subball of every
nonempty open subset of the upper half-space for every nonzero circle radius
and every triple of distinct real eigenvalues. A fourth distinct eigenmode
rules out both the invertible and fixed singular Hessian branches. -/
theorem helmholtz_distance_cone_witness {c μ ν σ : ℝ}
    (hc : c ≠ 0) (hd : μ ≠ ν ∧ μ ≠ σ ∧ ν ≠ σ)
    (ho : IsOpen B) (hB : B ⊆ Heat.Weighted.upper) (hu : B.Nonempty) :
    let a := DistanceCone.mode c μ
    let b := DistanceCone.mode c ν
    let d := DistanceCone.mode c σ
    (∀ q : ℝ, 4 * (q * deriv (deriv (DistanceCone.profile μ)) q +
      deriv (DistanceCone.profile μ) q) = μ * DistanceCone.profile μ q) ∧
    (∀ p ∈ B, Heat.gradient Heat.Weighted.H p ⬝ᵥ
      Heat.gradient (DistanceCone.q c) p =
      Heat.Weighted.H p * (c / Heat.Weighted.r p - 1)) ∧
    ∃ p R, 0 < R ∧ ball p R ⊆ B ∧
      (∀ y ∈ ball p R, y 2 ≠ 0 ∧ 0 < DistanceCone.q c y ∧
        regular a b y ∧ regular b d y ∧ regular d a y) ∧
      Triple (ball p R) a b d μ ν σ ∧
      pairRank (ball p R) a b = 3 ∧
      Belongs (ball p R) a b d .three ∧
      ¬ Branch.HasInverse (ball p R) a b d ∧
      ¬ Branch.SingularFixed (ball p R) a b ∧
      Branch.Kind.Applies (ball p R) a b d .moving ∧
      ∀ y ∈ ball p R, Bivariate.discriminant (wedge a b y) = 0 :=
  ⟨DistanceCone.ode_profile μ, fun _ hp => DistanceCone.Hq c (hB hp),
    DistanceCone.balls hc hd ho hB hu⟩

open Heat.Helmholtz.Witness in
/-- The tilted-cylinder Class 4 witness realizes the hyperbolic rank-two
branch for every triple of distinct positive real eigenvalues. -/
theorem helmholtz_tilted_witness {μ ν σ : ℝ}
    (hμ : 0 < μ) (hν : 0 < ν) (hσ : 0 < σ) (hd : μ ≠ ν ∧ μ ≠ σ ∧ ν ≠ σ)
    (ho : IsOpen B) (hu : B.Nonempty) :
    let a := Tilted.mode μ
    let b := Tilted.mode ν
    let d := Tilted.mode σ
    (∀ p, 0 < Tilted.v p →
      Heat.Flows.gram Tilted.u Tilted.rho p = ![1, 0, 1] + Tilted.tParam p • ![0, 1, 0]) ∧
    ∃ p R, 0 < R ∧ ball p R ⊆ B ∧
      (∀ y ∈ ball p R, y 0 ≠ 0 ∧ 0 < Tilted.v y ∧ Tilted.jac μ ν y ≠ 0) ∧
      Triple (ball p R) a b d μ ν σ ∧
      pairRank (ball p R) a b = 2 ∧
      Belongs (ball p R) a b d .two ∧
      Bivariate.discriminant (![0, 1, 0] : R3) < 0 :=
  ⟨fun _ hv => Tilted.gram_urho hv, Tilted.balls hμ hν hσ hd ho hu⟩

end Helmholtz

end Referee

#print axioms Heat.sweep_zero
#print axioms Heat.generate_fixed
#print axioms Heat.classification
#print axioms Heat.ordinary
#print axioms Heat.gram_test
#print axioms Referee.sextics
#print axioms Referee.rows
#print axioms Heat.chord
#print axioms Heat.no_seven
#print axioms Heat.some_stable
#print axioms Heat.iterate_closure
#print axioms Heat.pole_excluded
#print axioms Heat.simple_excluded
#print axioms Heat.cubic_excluded
#print axioms Heat.harmonic_rigidity
#print axioms Heat.no_transverse
#print axioms Heat.dependent_stays
#print axioms Heat.trace_injective
#print axioms Heat.quartic_dichotomy
#print axioms Referee.quartic
#print axioms Referee.weighted_classification
#print axioms Referee.weighted_cone
#print axioms Referee.weighted_gaussian
#print axioms Referee.helmholtz_rank
#print axioms Referee.helmholtz_partition
#print axioms Referee.killing_rigidity
#print axioms Referee.helmholtz_dependent
#print axioms Referee.helmholtz_entire
#print axioms Referee.helmholtz_examples
#print axioms Referee.helmholtz_orbits
#print axioms Referee.fourier_bessel
#print axioms Referee.bessel_normalization
#print axioms Referee.helmholtz_series
#print axioms Referee.helmholtz_extension
#print axioms Referee.helmholtz_triple_extension
#print axioms Referee.holomorphic_product
#print axioms Referee.holomorphic_cubic
#print axioms Referee.gram_stationary
#print axioms Referee.helmholtz_line
#print axioms Referee.helmholtz_line_iff
#print axioms Referee.helmholtz_profile_jet
#print axioms Referee.helmholtz_five_modes
#print axioms Referee.helmholtz_plane
#print axioms Referee.helmholtz_plane_iff
#print axioms Referee.helmholtz_unique_completion
#print axioms Referee.helmholtz_four_modes
#print axioms Referee.helmholtz_fixed_completion
#print axioms Referee.helmholtz_three_modes
#print axioms Referee.helmholtz_simple_spectrum
#print axioms Referee.helmholtz_cone_spectrum
#print axioms Referee.heat_envelopes
#print axioms Referee.heat_parallel_iff
#print axioms Referee.heat_curved_iff
#print axioms Referee.heat_envelopes_global
#print axioms Referee.holomorphic_product_iff
#print axioms Referee.holomorphic_product_unique
#print axioms Referee.holomorphic_cubic_line
#print axioms Referee.helmholtz_symbol_detection
#print axioms Referee.helmholtz_third_jet
#print axioms Referee.helmholtz_three_lines
#print axioms Referee.helmholtz_twelve
#print axioms Referee.helmholtz_seven_rows
#print axioms Referee.helmholtz_two_parameters
#print axioms Referee.helmholtz_intrinsic
#print axioms Referee.helmholtz_moving_seed
#print axioms Referee.helmholtz_moving
#print axioms Referee.helmholtz_propagation
#print axioms Referee.helmholtz_moving_global
#print axioms Referee.helmholtz_fixed_charts
#print axioms Referee.helmholtz_scalar
#print axioms Referee.helmholtz_scalar_rank
#print axioms Referee.helmholtz_scalar_germ
#print axioms Referee.helmholtz_scalar_global
#print axioms Referee.helmholtz_scalar_cells
#print axioms Referee.helmholtz_scalar_marked
#print axioms Referee.helmholtz_fixed_global
#print axioms Referee.helmholtz_invertible_seeds
#print axioms Referee.helmholtz_invertible_bound
#print axioms Referee.helmholtz_invertible_global
#print axioms Referee.helmholtz_invertible_atlas
#print axioms Referee.helmholtz_class_five
#print axioms Referee.helmholtz_exact_symbol
#print axioms Referee.helmholtz_invertible_alternatives
#print axioms Referee.helmholtz_recovery_atlas
#print axioms Referee.helmholtz_recovery_global
#print axioms Referee.helmholtz_singular_atlas
#print axioms Referee.helmholtz_singular_direction
#print axioms Referee.helmholtz_angular_converse
#print axioms Referee.helmholtz_root_atlas
#print axioms Referee.helmholtz_hyperbolic
#print axioms Referee.helmholtz_root_alternatives
#print axioms Referee.helmholtz_elliptic_atlas
#print axioms Referee.helmholtz_elliptic_direction
#print axioms Referee.helmholtz_unit_profile
#print axioms Referee.helmholtz_unit_converse
#print axioms Referee.helmholtz_rank_two_alternatives
#print axioms Referee.helmholtz_class_four
#print axioms Referee.helmholtz_unit_geometry
#print axioms Referee.helmholtz_repeated_geometry
#print axioms Referee.helmholtz_rational_field
#print axioms Referee.helmholtz_rational_closure
#print axioms Referee.helmholtz_rational_four
#print axioms Referee.helmholtz_rational_atlas
#print axioms Referee.commuting_analytic_realization
#print axioms Referee.helmholtz_rational_criterion
#print axioms Referee.helmholtz_rational_charts
#print axioms Referee.helmholtz_seven_row_realization
#print axioms Referee.helmholtz_seven_row_atlas
#print axioms Referee.helmholtz_moving_realization
#print axioms Referee.helmholtz_invertible_realization
#print axioms Referee.helmholtz_invertible_cover
#print axioms Referee.quasilinear_analytic_realization
#print axioms Referee.helmholtz_two_control_cover
#print axioms Referee.helmholtz_two_control_rule
#print axioms Referee.helmholtz_two_control_realization
#print axioms Referee.ordinary_differential_basis
#print axioms Referee.helmholtz_finite_line_tests
#print axioms Referee.driven_polynomial_ode
#print axioms Referee.helmholtz_two_inputs
#print axioms Referee.helmholtz_fixed_realization
#print axioms Referee.helmholtz_fixed_cover
#print axioms Referee.helmholtz_zero_or_two
#print axioms Referee.helmholtz_class_five_generation
#print axioms Referee.rational_line_inputs
#print axioms Referee.helmholtz_constant_transnormal
#print axioms Referee.helmholtz_constant_independent
#print axioms Referee.helmholtz_constant_general
#print axioms Referee.helmholtz_dependent_domain
#print axioms Referee.helmholtz_constant_distance
#print axioms Referee.helmholtz_constant_generation
#print axioms Referee.helmholtz_reduced_charts
#print axioms Referee.helmholtz_route
#print axioms Referee.helmholtz_continuation
#print axioms Referee.helmholtz_cylinder_witness
#print axioms Referee.helmholtz_drift_witness
#print axioms Referee.helmholtz_cubic_witness
#print axioms Referee.helmholtz_quintic_witness
#print axioms Heat.Helmholtz.Witness.DistanceCone.ode_profile
#print axioms Heat.Helmholtz.Witness.DistanceCone.lap_comp
#print axioms Heat.Helmholtz.Witness.DistanceCone.gram_Hq
#print axioms Heat.Helmholtz.Witness.DistanceCone.radius_det_q_ne
#print axioms Heat.Helmholtz.Witness.DistanceCone.rank_Hq
#print axioms Heat.Helmholtz.Witness.DistanceCone.arc_rank_ge_three
#print axioms Heat.Helmholtz.Witness.DistanceCone.classify
#print axioms Heat.Helmholtz.Witness.Tilted.gram_urho
#print axioms Heat.Helmholtz.Witness.Tilted.arc_rank_two
#print axioms Referee.helmholtz_distance_cone_witness
#print axioms Referee.helmholtz_tilted_witness
#print axioms Heat.Helmholtz.Witness.Helical.triple
#print axioms Heat.Helmholtz.Witness.Helical.class_three
#print axioms Heat.Helmholtz.Witness.ClassOne.ball_cert
#print axioms Heat.Helmholtz.Witness.ClassOne.class_one
#print axioms Heat.Helmholtz.Witness.Dag.branch84
#print axioms Heat.Helmholtz.Witness.Dag.branch85
#print axioms Heat.Helmholtz.SolidHarmonic.almansi_exists
#print axioms Heat.Helmholtz.SolidHarmonic.helmPoly_unique
#print axioms Heat.Helmholtz.SolidHarmonic.harm_orthogonal
#print axioms Heat.Helmholtz.SolidHarmonic.harm_mean_value
#print axioms Heat.Helmholtz.SolidHarmonic.polyOfPiece_helm
#print axioms Heat.Helmholtz.SolidHarmonic.sup_le_l2Norm
#print axioms Heat.Helmholtz.SolidHarmonic.growth_iff_limsup
#print axioms Heat.Helmholtz.SolidHarmonic.extends_iff_solid_harmonic
#print axioms Heat.Global.RayReach.lens_margin
#print axioms Heat.Global.RayReach.lens_complex_ball
#print axioms Heat.Global.RayReach.lens_real_eq
#print axioms Heat.Global.RayReach.lensMap_analyticOn
#print axioms Heat.Global.RayReach.lensInv_lensMap
#print axioms Heat.Global.ChainProlong.prolong_dims
#print axioms Heat.Global.ChainProlong.matrix_mulVecLin_eq
#print axioms Heat.Global.ChainProlong.matrix_rank_eq_lin_rank
#print axioms Heat.Global.ChainProlong.exists_dir_rank_30
#print axioms Heat.Global.RayReach.localExtC_eq_real
#print axioms Heat.Global.RayReach.local_holomorphic_extension
#print axioms Heat.Global.RayReach.eq_zero_of_real_nhds_zero
#print axioms Heat.Global.RayReach.local_ext_unique
#print axioms Heat.Global.RayReach.global_holomorphic_extension
#print axioms Heat.Global.RayReach.ray_lens_analytic_and_series
#print axioms Heat.Global.RayReach.global_ext_unique
#print axioms Heat.Global.RayReach.global_heat_unique_from_germ
#print axioms Heat.Global.RayReach.global_heat_unique_spacetime
#print axioms Heat.Global.IntegralNonvanish.lintegral_inv_cube_top
#print axioms Heat.Global.IntegralNonvanish.nonvanishing_iff_lintegral_lt_top
#print axioms Heat.Global.IntegralNonvanish.exhaustBall_compact
#print axioms Heat.Global.IntegralNonvanish.exhaustBall_sub
#print axioms Heat.Global.IntegralNonvanish.exhaustBall_mono
#print axioms Heat.Global.IntegralNonvanish.exhaustBall_convex
#print axioms Heat.Global.IntegralNonvanish.exhaustBall_nhds
#print axioms Heat.Global.IntegralNonvanish.nonvanishing_iff_lintegral_lt_top_c1
#print axioms Heat.Global.IntegralNonvanish.nonvanishing_iff_lintegral_lt_top_ball
#print axioms Heat.Global.RayReach.global_holomorphic_joint_continuous
#print axioms Heat.Global.RayReach.ray_lens_uniform_series
#print axioms Heat.Global.RayReach.ray_series_normal_conv
#print axioms Heat.Global.ComplexPotentials.cpart_comp
#print axioms Heat.Global.ComplexPotentials.clap_comp
#print axioms Heat.Global.ComplexPotentials.model_2_eik_lap
#print axioms Heat.Global.ComplexPotentials.model_1a_from_sq
#print axioms Heat.Global.ComplexPotentials.model_1b_eik_lap
#print axioms Heat.Global.ComplexPotentials.model_1d_eik_lap
#print axioms Heat.Global.ComplexPotentials.model_1c_and_profiles
#print axioms Heat.Global.ComplexPotentials.profile_1a_1c_pde
