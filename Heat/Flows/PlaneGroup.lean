module

public import Heat.Flows.WaveDense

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


/-- An orientation-preserving group of Euclidean motions of the
transverse plane. A pair (a,b) acts by z ↦ az + b. -/
structure Motions where
  mem : ℂ → ℂ → Prop
  unit : ∀ {a b}, mem a b → ‖a‖ = 1
  one : mem 1 0
  mul : ∀ {a b c d}, mem a b → mem c d → mem (a*c) (a*d+b)
  inv : ∀ {a b}, mem a b → mem a⁻¹ (-(a⁻¹*b))

namespace Motions
variable (G : Motions) {c u v e : ℂ}

lemma ne (h : G.mem c u) : c ≠ 0 := by
  intro hc
  simpa [hc] using G.unit h

lemma diff (h : G.mem c u) (h' : G.mem c v) : G.mem 1 (u-v) := by
  simpa [mul_inv_cancel₀ (G.ne h),←mul_assoc,sub_eq_add_neg,add_comm] using G.mul h (G.inv h')

def translations : AddSubgroup ℂ where
  carrier := {u | G.mem 1 u}
  zero_mem' := G.one
  add_mem' := by
    intro a b ha hb
    simpa using G.mul (show G.mem 1 b from hb) (show G.mem 1 a from ha)
  neg_mem' := by
    intro a ha
    simpa using G.inv (show G.mem 1 a from ha)

def periods : Submodule ℤ ℂ := G.translations.toIntSubmodule
def parts : Set ℂ := {c | ∃ u, G.mem c u}

lemma normal (hc : c ∈ G.parts) (hv : v ∈ G.periods) : c*v ∈ G.periods := by
  obtain ⟨u,hu⟩ := hc
  have hh : G.mem c (c*v+u) := by simpa using G.mul hu (show G.mem 1 v from hv)
  change G.mem 1 (c*v)
  simpa using G.diff hh hu

/-- For planar motions, one nonzero discrete translation already
forces a finite group of linear parts. -/
theorem finite_parts [DiscreteTopology G.periods] (hv : v ∈ G.periods) (hn : v ≠ 0) :
    G.parts.Finite := by
  have H : IsClosed (X := ℂ) G.periods := G.periods.toAddSubgroup.isClosed_of_discreteTopology
  have hf := Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
    (Metric.isBounded_closedBall (x := (0:ℂ)) (r := ‖v‖)) H
  have hi : Function.Injective (fun z : ℂ => z*v) := fun _ _ he => mul_right_cancel₀ hn he
  apply (hf.preimage hi.injOn).subset
  intro z hz
  refine ⟨?_,G.normal hz hv⟩
  obtain ⟨u,hu⟩ := hz
  simp [Metric.mem_closedBall,G.unit hu]

lemma center (h : G.periods = ⊥) (hc : G.mem c u) (hn : c ≠ 1) (he : G.mem e v) :
    e * (u/(1-c)) + v = u/(1-c) := by
  have h₁ := G.mul hc he
  have h₂ := G.mul he hc
  rw [mul_comm e c] at h₂
  have ht : c*v+u-(e*u+v) ∈ G.periods := G.diff h₁ h₂
  rw [h] at ht
  change c*v+u-(e*u+v) = 0 at ht
  have hn' := sub_ne_zero.mpr (Ne.symm hn)
  field_simp
  linear_combination -ht

end Motions

end Planar
end Frequencies
end Heat.Flows
