module

public import Heat.Flows.TransportStates

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Frobenius
open Metric
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {J K : Segment} {p q : Labels} {x y : ℝ} {C D : Labels → E →L[ℝ] E}



variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ι : Type*} {R : ι → Labels → E →L[ℝ] F} {S T : ι → ι}


variable [CompleteSpace E] [CompleteSpace F]

/-- Evaluation at any two points identifies the spaces of admissible states.
The rank cannot jump even where the first few constraints lose rank. -/
theorem transfer (hc : ∀ r ∈ J.whole, ∀ s ∈ K.whole, Constrained R S T C D (place r s))
    (hp : p ∈ box J K) (hq : q ∈ box J K) :
    Nonempty ((admissible R p) ≃ₗ[ℝ] (admissible R q)) := by
  have hreg := fun r hr s hs => (hc r hr s hs).regular
  choose f hf hu hv using fun z : admissible R p => realize hc hp
    (show Satisfies R p z.val from z.property)
  let L : admissible R p →ₗ[ℝ] admissible R q := {
    toFun := fun z => ⟨f z q,hv z q hq⟩
    map_add' := by
      intro a b
      apply Subtype.ext
      exact unique_regular hreg hp (hu (a+b))
        (fun r hr => (hu a r hr).add (hu b r hr))
        (by simp only [hf,Submodule.coe_add]) hq
    map_smul' := by
      intro c a
      apply Subtype.ext
      exact unique_regular hreg hp (hu (c • a))
        (fun r hr => (hu a r hr).smul c)
        (by simp only [hf,Submodule.coe_smul]) hq }
  refine ⟨LinearEquiv.ofBijective L ⟨?_,?_⟩⟩
  · intro a b he
    have h := unique_regular hreg hq (hu a) (hu b) (congrArg Subtype.val he) hp
    exact Subtype.ext ((hf a).symm.trans (h.trans (hf b)))
  intro z
  obtain ⟨g,hg,hg',hz⟩ := realize hc hq (show Satisfies R q z.val from z.property)
  let w : admissible R p := ⟨g p,hz _ hp⟩
  exact ⟨w,Subtype.ext ((unique_regular hreg hp (hu w) hg' (hf w) hq).trans hg)⟩

end Frobenius
end Heat.Flows
