module

public import Heat.Flows.CyclicColumn
public import Heat.Flows.SnapshotSign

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

variable {U : Set Point}

variable (e : core ho E ≃ₗ[ℝ] Coeff n)


theorem near {f g : Scalar} (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x)
    (h : regular f g x) : ∀ᶠ y in 𝓝 x, regular f g y := by
  have hl := continuousAt_pi.mp (gradient_cont hf.contDiffAt)
  have hr := continuousAt_pi.mp (gradient_cont hg.contDiffAt)
  have hc : ContinuousAt (fun y => gradient f y ⨯₃ gradient g y) x := by
    apply continuousAt_pi.mpr
    intro i
    fin_cases i
    · exact ((hl 1).mul (hr 2)).sub ((hl 2).mul (hr 1))
    · exact ((hl 2).mul (hr 0)).sub ((hl 0).mul (hr 2))
    · exact ((hl 0).mul (hr 1)).sub ((hl 1).mul (hr 0))
  exact hc.eventually_ne h

lemma membership (v : Coeff n) (hx : x ∈ B) (hi : IsOpen I) (hn : I.Nonempty)
    {w : Coeff n} (hw : w ∈ chain (matrix e) v n) :
    gradient (field e w) x ∈ Submodule.span ℝ ((fun s => gradient (flow e v s) x) '' I) := by
  have he := congrArg (Submodule.map (FiniteHeat.grad e hx)) (orbit_span (matrix e) v hi hn)
  rw [Submodule.map_span,image_image] at he
  have hm : FiniteHeat.grad e hx w ∈ (chain (matrix e) v n).map (FiniteHeat.grad e hx) :=
    ⟨w,hw,rfl⟩
  rw [← he] at hm
  exact hm

theorem spans (h : Chart U a b) (hs : U ⊆ B)
    (hd : ∀ y ∈ U, ∀ z ∈ U, arcs U a b y z → E y z)
    (hx : x ∈ U) (hi : IsOpen I) (hn : I.Nonempty)
    (hr : regular (field e v) (field e (matrix e v)) x) :
    Spanning (flow e v) I x := by
  let W := Submodule.span ℝ ((fun s => gradient (flow e v s) x) '' I)
  have hl : Submodule.span ℝ {gradient (field e v) x,gradient (field e (matrix e v)) x} ≤ W := by
    apply Submodule.span_le.mpr
    refine insert_subset (membership e v (hs hx) hi hn ?_)
      (singleton_subset_iff.mpr (membership e v (hs hx) hi hn ?_))
    · have hv := chain_all (matrix e) v 0
      rw [pow_zero] at hv
      exact hv
    · simpa using chain_all (matrix e) v 1
  have hu : W ≤ Submodule.span ℝ {gradient a x,gradient b x} := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s,_,rfl⟩
    have hh := (field_stable e (evolve (matrix e) v s)).spatial
    obtain ⟨r,t,he⟩ := h.gradient_germ (fun _ hy => (hh.1 _ (hs hy)).contDiffAt)
      (arcs_iff.mp fun _ hy _ hz h' => hh.2 _ (hs hy) _ (hs hz) (hd _ hy _ hz h')) hx
    exact Submodule.mem_span_pair.mpr ⟨r,t,(he.self_of_nhds rfl rfl).symm⟩
  exact le_antisymm ((Submodule.finrank_mono hu).trans_eq (rank_of_regular (h.reg _ hx)))
    ((rank_of_regular hr).symm.trans_le (Submodule.finrank_mono hl))

end Cyclic
end Heat.Flows
