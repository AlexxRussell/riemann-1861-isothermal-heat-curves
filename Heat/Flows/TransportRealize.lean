module

public import Heat.Flows.TransportClosed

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

theorem realize (hc : ∀ r ∈ J.whole, ∀ s ∈ K.whole, Constrained R S T C D (place r s))
    (hp : p ∈ box J K) {z : E} (hz : Satisfies R p z) :
    ∃ f : Labels → E, f p = z ∧ (∀ q ∈ box J K, Parallel C D q f) ∧
      ∀ q ∈ box J K, Satisfies R q (f q) := by
  have hh (r) (hr : r ∈ J.inner) (s) (hs : s ∈ K.inner) :=
    hc r (J.inner_subset hr) s (K.inner_subset hs)
  have hl (s) (hs : s ∈ K.inner) := carry (γ := fun r => place r s) (J := J)
    (fun r _ => analytic_x r s) (fun r _ => place_x r s)
    (fun r hr => (hh r hr s hs).regular.1) (fun r hr => (hh r hr s hs).rows)
    (fun r hr => (hh r hr s hs).first)
  have hv (r) (hr : r ∈ J.inner) := carry (γ := place r) (J := K)
    (fun s _ => analytic_y r s) (fun s _ => place_y r s)
    (fun s hs => (hh r hr s hs).regular.2) (fun s hs => (hh r hr s hs).rows)
    (fun s hs => (hh r hr s hs).second)
  have h₀ : Satisfies R (place (p 0) (p 1)) z := by rwa [place_coords]
  have hreg := fun r hr s hs => (hc r hr s hs).regular
  obtain ⟨u,hu,hw,hz'⟩ := (square hreg).constrained
    (fun r s => Satisfies R (place r s)) hl hv (fun r hr s hs => (hh r hr s hs).flat)
    hp.1 hp.2 z h₀
  refine ⟨solution u,hu,fun _ hq => to_parallel hreg hw hq,?_⟩
  intro q hq
  have h := hz' (q 0) hq.1 (q 1) hq.2
  rw [place_coords] at h
  exact h

end Frobenius
end Heat.Flows
