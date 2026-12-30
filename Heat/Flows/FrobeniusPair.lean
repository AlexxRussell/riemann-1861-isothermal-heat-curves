module

public import Heat.Flows.FrobeniusMultiply
public import Mathlib.Topology.Order.ProjIcc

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


lemma clip_cont : Continuous J.clip := continuous_projIcc

def ofPair (f g : ℝ → E) (hf : ContinuousOn f J.whole) (hg : ContinuousOn g J.whole)
    (hd : ∀ x ∈ J.inner, HasDerivAt f (g x) x) : J.space E := by
  refine ⟨(⟨_,continuousOn_iff_continuous_domRestrict.mp hf⟩,
    ⟨_,continuousOn_iff_continuous_domRestrict.mp hg⟩),?_⟩
  intro x hx
  change HasDerivAt (fun t => f (J.clip t)) (g (J.clip x)) x
  rw [J.inside (J.inner_subset hx)]
  apply (hd x hx).congr_of_eventuallyEq
  filter_upwards [J.nearby hx] with t ht
  rw [ht]

lemma get_ofPair {f g : ℝ → E} {hf : ContinuousOn f J.whole} {hg : ContinuousOn g J.whole}
    {hd : ∀ x ∈ J.inner, HasDerivAt f (g x) x} {x : ℝ} (hx : x ∈ J.whole) :
    J.get x (J.ofPair f g hf hg hd) = f x :=
  congrArg f (J.inside hx)

lemma slope_ofPair {f g : ℝ → E} {hf : ContinuousOn f J.whole} {hg : ContinuousOn g J.whole}
    {hd : ∀ x ∈ J.inner, HasDerivAt f (g x) x} {x : ℝ} (hx : x ∈ J.whole) :
    J.slope x (J.ofPair f g hf hg hd) = g x :=
  congrArg g (J.inside hx)

theorem continuous_family {I : Type*} [TopologicalSpace I] (f : I → J.space E)
    (hf : Continuous (fun z : I × ↥J.whole => (f z.1).val.1 z.2))
    (hg : Continuous (fun z : I × ↥J.whole => (f z.1).val.2 z.2)) :
    Continuous f := by
  exact continuous_induced_rng.mpr ((ContinuousMap.continuous_of_continuous_uncurry _ hf).prodMk
    (ContinuousMap.continuous_of_continuous_uncurry _ hg))

end Segment
end Frobenius
end Heat.Flows
