module

public import Heat.Flows.PlaneRadial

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

/-- If the group has no translations, it has a common centre.
An infinite rotation group is allowed. -/
lemma fixed_center (hp : G.periods = ⊥) : ∃ z : ℂ, ∀ c u, G.mem c u → c*z+u = z := by
  by_cases h : ∃ c u, G.mem c u ∧ c ≠ 1
  · obtain ⟨c,u,hc,hn⟩ := h
    exact ⟨_,fun _ _ => G.center hp hc hn⟩
  refine ⟨0,fun c u he => ?_⟩
  have hc : c = 1 := Classical.byContradiction fun hn => h ⟨c,u,he,hn⟩
  subst c
  have hu : u ∈ G.periods := he
  rw [hp] at hu
  rw [mul_zero,zero_add]
  exact hu

lemma common_radius (he : G.covers R B (fibres a b)) (ho : IsOpen B) (hp : G.periods = ⊥) :
    ∃ z, Nonempty (Radial B a b (R.distanceSq z) 4) := by
  obtain ⟨z,hz⟩ := G.fixed_center hp
  refine ⟨z,⟨⟨ho,⟨fun x _ => R.ana z x,?_⟩,R.ana z,R.square z,R.lap z,by norm_num⟩⟩⟩
  intro x hx y hy heq
  obtain ⟨c,u,h,hm⟩ := he x hx y hy heq
  have hh : R.proj x - z = c*(R.proj y-z) := by
    rw [hm]
    linear_combination hz c u h
  rw [R.normSq,R.normSq,hh,norm_mul,G.unit h,one_mul]

/-- Infinite observation rank occurs in every open patch. Only
discreteness of the translations is needed. No freeness, finiteness
of the point group or regularity of an orbit map is assumed. -/
theorem dense [DiscreteTopology G.periods] (he : G.covers R B (fibres a b))
    (h : Chart B a b) (hi : IsOpen I) (ht : I.Nonempty)
    (U : Set Point) (ho : IsOpen U) (hn : U.Nonempty) (hs : U ⊆ B) :
    ∃ p ∈ U, ∃ v, direction a b p v ∧ ¬ FiniteDimensional ℝ (traces B (fibres a b) I p v) := by
  by_cases hp : G.periods = ⊥
  · obtain ⟨z,⟨K⟩⟩ := G.common_radius R he h.dom hp
    obtain ⟨p,hp',hg⟩ := R.noncritical z ho hn
    have hh := K.infinite hi ht (hs hp') (dot_pos hg).ne'
    exact ⟨p,hp',_,admissible h (hs hp') hh,hh⟩
  obtain ⟨v,hv,hv'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp
  exact G.finite_case R (G.finite_parts hv hv') he h hi ht U ho hn hs

end Motions

end Planar
end Frequencies
end Heat.Flows
