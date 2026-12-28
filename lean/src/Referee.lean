import Heat.Ordinary
import Heat.Gram
import Heat.Chord
import Heat.Iterates
import Heat.Obstructions
import Heat.Fibre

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

theorem sextics (v : MvPolynomial (Fin 3) ℝ) :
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
