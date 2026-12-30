module

public import Heat.Flows.FrobeniusParallel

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


variable [CompleteSpace E]

omit [CompleteSpace E] in
lemma from_parallel {f : Labels → E} (hf : ∀ q ∈ box J K, Parallel C D q f) :
    Horizontal J K (along C) (along D) (fun r s => f (place r s)) := by
  have h (r) (hr : r ∈ J.inner) (s) (hs : s ∈ K.inner) : Parallel C D (place r s) f := by
    apply hf
    change coords (coords.symm (r,s)) ∈ J.inner ×ˢ K.inner
    rw [coords.apply_symm_apply]
    exact ⟨hr,hs⟩
  refine ⟨?_,?_,?_⟩
  · intro r hr s hs
    change ContinuousAt (f ∘ coords.symm) (r,s)
    exact ((h r hr s hs).1 1).continuousAt.comp
      (f := coords.symm) (x := (r,s)) coords.symm.continuous.continuousAt
  · intro r hr s hs
    have hh := h r hr s hs
    have hd := ((hh.1 1).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt r
      (place_x r s)
    exact hd.congr_deriv hh.2.1
  intro r hr s hs
  have hh := h r hr s hs
  have hd := ((hh.1 1).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s
    (place_y r s)
  exact hd.congr_deriv hh.2.2

theorem unique_regular (hc : ∀ r ∈ J.whole, ∀ s ∈ K.whole, Regular C D (place r s))
    (hp : p ∈ box J K) {f g : Labels → E} (hf : ∀ q ∈ box J K, Parallel C D q f)
    (hg : ∀ q ∈ box J K, Parallel C D q g) (he : f p = g p) :
    EqOn f g (box J K) := by
  have hr : f (place (p 0) (p 1)) = g (place (p 0) (p 1)) := by rwa [place_coords]
  have hu := Horizontal.unique (square hc) (from_parallel hf) (from_parallel hg) hp.1 hp.2 hr
  intro q hq
  have ht := hu (q 0) hq.1 (q 1) hq.2
  simpa only [place_coords] using ht

theorem unique (hc : ∀ r ∈ J.whole, ∀ s ∈ K.whole, Flat C D (place r s))
    (hp : p ∈ box J K) {f g : Labels → E} (hf : ∀ q ∈ box J K, Parallel C D q f)
    (hg : ∀ q ∈ box J K, Parallel C D q g) (he : f p = g p) :
    EqOn f g (box J K) :=
  unique_regular (fun _ hr _ hs => (hc _ hr _ hs).regular) hp hf hg he

theorem integrate (hc : ∀ r ∈ J.whole, ∀ s ∈ K.whole, Flat C D (place r s))
    (hp : p ∈ box J K) (z : E) :
    ∃ f : Labels → E, f p = z ∧ (∀ q ∈ box J K, Parallel C D q f) ∧
      ∀ g : Labels → E, g p = z → (∀ q ∈ box J K, Parallel C D q g) → EqOn g f (box J K) := by
  have hreg := fun r hr s hs => (hc r hr s hs).regular
  obtain ⟨u,hu,hv⟩ := (square hreg).integrate
    (fun _ hr _ hs => (hc _ (J.inner_subset hr) _ (K.inner_subset hs)).compatible) hp.1 hp.2 z
  have hf : ∀ q ∈ box J K, Parallel C D q (solution u) := fun _ hq => to_parallel hreg hv hq
  refine ⟨solution u,hu,hf,fun g he hg => unique hc hp hg hf ?_⟩
  exact he.trans hu.symm

theorem local_solution (hc : ∀ᶠ q in 𝓝 p, Flat C D q) :
    ∃ U ∈ 𝓝 p, IsOpen U ∧ ∀ z : E, ∃ f : Labels → E, f p = z ∧
      (∀ q ∈ U, Parallel C D q f) ∧ ∀ g : Labels → E, g p = z →
      (∀ q ∈ U, Parallel C D q g) → EqOn g f U := by
  obtain ⟨J,K,hp,hh⟩ := rectangle hc
  exact ⟨box J K,(box_open J K).mem_nhds hp,box_open J K,integrate hh hp⟩

end Frobenius
end Heat.Flows
