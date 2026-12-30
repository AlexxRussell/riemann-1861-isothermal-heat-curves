module

public import Heat.Flows.FrobeniusGraph

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Frobenius
open Metric
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Segment
variable (J : Segment)


variable {A : ℝ → E →L[ℝ] E}

theorem control (h : ContinuousOn A J.whole) :
    ∃ K : ℝ≥0, Control (fun t => A t) J.lo J.hi K := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn h
  refine ⟨C.toNNReal,fun z => h.clm_apply continuousOn_const,fun t ht => ?_,
    fun t _ => map_zero (A t)⟩
  apply (A t).lipschitzWith.weaken
  exact NNReal.coe_le_coe.mp ((hC t ht).trans (Real.le_coe_toNNReal C))

theorem unique {f g : ℝ → E} {c : ℝ} (h : ContinuousOn A J.whole)
    (hc : c ∈ J.inner) (hf : ∀ s ∈ J.inner, HasDerivAt f (A s (f s)) s)
    (hg : ∀ s ∈ J.inner, HasDerivAt g (A s (g s)) s) (he : f c = g c) :
    EqOn f g J.inner := by
  obtain ⟨K,hK⟩ := J.control h
  exact ODE_solution_unique_of_mem_Ioo (v := fun t => A t) (s := fun _ => Set.univ)
    (fun _ ht => (hK.lip _ (J.inner_subset ht)).lipschitzOnWith) hc
    (fun _ ht => ⟨hf _ ht,mem_univ _⟩) (fun _ ht => ⟨hg _ ht,mem_univ _⟩) he

theorem integrate [CompleteSpace E] {c : ℝ} (h : ContinuousOn A J.whole)
    (hc : c ∈ J.whole) (z : E) :
    ∃ f, f c = z ∧ ContinuousOn f J.whole ∧
      ∀ t ∈ J.inner, HasDerivAt f (A t (f t)) t := by
  obtain ⟨_,hK⟩ := J.control h
  exact hK.integrate hc z

end Segment
end Frobenius
end Heat.Flows
