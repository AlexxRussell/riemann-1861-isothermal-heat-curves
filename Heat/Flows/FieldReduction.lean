module

public import Heat.Flows.PlaneOrbit
public import Heat.Flows.FieldLinearTest

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Frequencies
open Snapshot Heat.Helmholtz FiniteHeat Fixed EqualMetric Polynomial

variable {B : Set Point} {I : Set ℝ} {a b f : Scalar} {x y d w : Point}
    {E : Point → Point → Prop} {ho : IsOpen B} {μ : ℝ}

open Planar Fields TwoSheet

/-- An identification is allowed whenever its projection is a
pair in one orbit. The deck action does not have to be free. -/
def planar (B : Set Point) (a b : Scalar) :=
  ∃ (G : Motions) (R : Plane), DiscreteTopology G.periods ∧ G.covers R B (fibres a b)

theorem planar_rank (h : Chart B a b) (hn : B.Nonempty)
    (hi : IsOpen I) (ht : I.Nonempty) (hp : planar B a b) :
    ∃ p ∈ B, ∃ v, direction a b p v ∧ ¬ FiniteDimensional ℝ (traces B (fibres a b) I p v) := by
  obtain ⟨G,R,hd,he⟩ := hp
  exact G.dense R he h hi ht B h.dom hn (subset_refl _)

/-- Reduction for a prescribed system with all directional ranks at
most three. Only the parallel case outside the planar group criterion
is left by the two-sheet and radial arguments. -/
theorem reduction (h : Chart B a b) (hc : IsPreconnected B) (hn : B.Nonempty)
    (hi : IsOpen I) (hj : IsPreconnected I) (ht : I.Nonempty)
    (hr : ∀ z ∈ B, ∀ v, direction a b z v → small B (fibres a b) I z v 3)
    (hz : ∀ z ∈ B, ∀ d, ¬ Z₀ B (fibres a b) I a b z d)
    (hb : ∀ z ∈ B, ¬ B₁ B (fibres a b) I a b z) :
    (linearTest h.dom a b hi 13 ∧
      (proportional B (fibres a b) a b → linearTest h.dom a b hi 7)) ∨
    ((∀ x ∈ B, ∀ y ∈ B, fibres a b x y → gram a b x = gram a b y) ∧
      (∃ d : Point, d ≠ 0 ∧ Kills B d 0 a ∧ Kills B d 0 b) ∧ ¬ planar B a b) := by
  by_cases hs : ∀ x ∈ B, ∀ y ∈ B, fibres a b x y → gram a b x = gram a b y
  · refine Or.inr ⟨hs,translation (of_rank h hc hi hz hs) hn hi ht
      (fun x hx v hd => (hr x hx v hd).1),?_⟩
    intro hp
    obtain ⟨x,hx,v,hd,hf⟩ := planar_rank h hn hi ht hp
    exact hf (hr _ hx _ hd).1
  push Not at hs
  obtain ⟨x,hx,y,hy,he,hg⟩ := hs
  exact Or.inl (changed_metric h hc hi hj ht hr hz hb hx
    (y := y) ⟨hy,pair_eq_iff.mp (Eq.symm he)⟩ hg)

end Frequencies
end Heat.Flows
