module

public import Heat.Flows.CyclicSlide

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Cyclic
open Snapshot FiniteHeat

variable {n d : ℕ} {G : Coeff n →ₗ[ℝ] Point} {A : Coeff n →L[ℝ] Coeff n}
    {v : Coeff n} {x : Point} {E : Point → Point → Prop} {B : Set Point}
    {ho : IsOpen B} {I : Set ℝ} {a b : Scalar} {u : ℝ → Scalar}


theorem select (v : Coeff n) (s t : ℝ)
    (h : G (evolve A v s) ⨯₃ G (evolve A v t) ≠ 0) :
    ∃ w, G w ⨯₃ G (A w) ≠ 0 := by
  by_contra! hh
  let w := evolve A v s
  have hz : chain A w n ≤ LinearMap.ker ((crossProduct (G w)).comp G) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,_,rfl⟩
    exact orbit_zero hh w i
  have hw := chain_all A w 0
  rw [pow_zero] at hw
  have hv : v ∈ chain A w n := by
    have ht : evolve A w (-s) ∈ chain A w n :=
      evolve_mem (fun _ hc => invariant A w hc) hw (-s)
    rwa [show evolve A w (-s) = v from FiniteHeat.inverse _ _ _] at ht
  exact h (hz (evolve_mem (fun _ hc => invariant A w hc) hv t))

theorem initial (e : core ho E ≃ₗ[ℝ] Coeff n) (hi : IsOpen I) (hj : IsPreconnected I)
    (hx : x ∈ B) (hu : solves B E I u) (hs : Spanning u I x) :
    ∃ w, regular (field e w) (field e (matrix e w)) x := by
  obtain ⟨s,h₁,t,h₂,hr⟩ := spanning_pair hs
  obtain ⟨v,he,_⟩ := (FiniteHeat.classification e hi hj ⟨s,h₁⟩).mp hu
  unfold regular at hr
  rw [grad_congr ((he s h₁).eventuallyEq_of_mem (ho.mem_nhds hx)),
    grad_congr ((he t h₂).eventuallyEq_of_mem (ho.mem_nhds hx))] at hr
  exact select (G := FiniteHeat.grad e hx) (A := matrix e) v s t hr

end Cyclic
end Heat.Flows
