module

public import Heat.Flows.PlaneFrame

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Frequencies
open Snapshot Heat.Helmholtz FiniteHeat Fixed EqualMetric Polynomial

variable {B : Set Point} {I : Set ℝ} {a b f : Scalar} {x y d w : Point}
    {E : Point → Point → Prop} {ho : IsOpen B} {μ : ℝ}

namespace Planar


namespace Motions
variable (G : Motions) (R : Plane)

def covers (B : Set Point) (E : Point → Point → Prop) :=
  ∀ x ∈ B, ∀ y ∈ B, E x y → ∃ c u, G.mem c u ∧ R.proj x = c * R.proj y + u

def offset (i : G.parts) := Classical.choose (show ∃ v, G.mem i.val v from i.property)

lemma rep (i : G.parts) : G.mem i.val (G.offset i) :=
  Classical.choose_spec (show ∃ v, G.mem i.val v from i.property)

def base : G.parts := ⟨1,0,G.one⟩

variable [Fintype G.parts]

def changeIndex {c u : ℂ} (h : G.mem c u) : G.parts ≃ G.parts :=
  Equiv.ofBijective
    (fun i : G.parts => ⟨i.val*c,_,G.mul (G.rep i) h⟩)
    (Finite.injective_iff_bijective.mp fun _ _ he =>
      Subtype.ext (mul_right_cancel₀ (G.ne h) (congrArg Subtype.val he)))

def images (hc : G.covers R B E) : Images B E (↥G.parts) G.periods where
  lin i := R.turn i.val
  offset := G.offset
  common k i j := (R.length k (G.unit (G.rep i))).trans (R.length k (G.unit (G.rep j))).symm
  perm := by
    intro x hx y hy he
    obtain ⟨c,u,h,heq⟩ := hc x hx y hy he
    let e := G.changeIndex h
    refine ⟨e,fun i => ?_⟩
    have hj : G.mem (i.val*c) (G.offset (e i)) := G.rep (e i)
    have hs := G.diff (G.mul (G.rep i) h) hj
    change i.val*R.proj x + G.offset i - (i.val*c*R.proj y + G.offset (e i)) ∈ G.periods
    rw [heq,show i.val*(c*R.proj y+u)+G.offset i-(i.val*c*R.proj y+G.offset (e i)) =
      i.val*u+G.offset i-G.offset (e i) by ring]
    exact hs

omit [Fintype G.parts] in
theorem finite_case [DiscreteTopology G.periods] (hp : G.parts.Finite)
    (he : G.covers R B (fibres a b)) (h : Chart B a b) (hi : IsOpen I) (ht : I.Nonempty)
    (U : Set Point) (ho : IsOpen U) (hn : U.Nonempty) (hs : U ⊆ B) :
    ∃ p ∈ U, ∃ v, direction a b p v ∧ ¬ FiniteDimensional ℝ (traces B (fibres a b) I p v) := by
  let := hp.fintype
  obtain ⟨d,hd⟩ := R.onto 1
  apply (G.images R he).dense_rank h hi ht G.base (d := d) _ U ho hn hs
  change (1:ℂ) * R.proj d ≠ 0
  rw [hd,one_mul]
  exact one_ne_zero

end Motions

end Planar
end Frequencies
end Heat.Flows
