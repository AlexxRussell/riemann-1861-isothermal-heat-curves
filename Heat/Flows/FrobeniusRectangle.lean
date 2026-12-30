module

public import Heat.Flows.FrobeniusDefect

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Frobenius
open Metric
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {J K : Segment} {x y : ℝ} {A B : ℝ → ℝ → E →L[ℝ] E}


variable {Ay Bx : ℝ → ℝ → E →L[ℝ] E}

structure Horizontal (J K : Segment) (A B : ℝ → ℝ → E →L[ℝ] E) (u : ℝ → ℝ → E) : Prop where
  cont : ∀ x ∈ J.inner, ∀ y ∈ K.inner, ContinuousAt (Function.uncurry u) (x,y)
  left : ∀ x ∈ J.inner, ∀ y ∈ K.inner, HasDerivAt (fun s => u s y) (A x y (u x y)) x
  right : ∀ x ∈ J.inner, ∀ y ∈ K.inner, HasDerivAt (u x) (B x y (u x y)) y

lemma curve_cont (f : ℝ → J.space E) (hc : ContinuousOn f K.whole) (hy : y ∈ K.inner) (x : ℝ) :
    ContinuousAt (fun z : ℝ × ℝ => J.get z.1 (f z.2)) (x,y) := by
  have h₁ := (hc.continuousAt (Icc_mem_nhds hy.1 hy.2)).comp
    (show ContinuousAt Prod.snd (x,y) from continuousAt_snd)
  have h₂ : ContinuousAt (fun z : ℝ × ℝ => (f z.2).val.1) (x,y) :=
    (continuous_fst.comp continuous_subtypeVal).continuousAt.comp h₁
  exact h₂.eval (J.clip_cont.continuousAt.comp continuousAt_fst)

def Carries (J : Segment) (C : ℝ → E →L[ℝ] E) (P : ℝ → E → Prop) :=
  ∀ f : ℝ → E, (∀ t ∈ J.inner, HasDerivAt f (C t (f t)) t) →
    ∀ r ∈ J.inner, P r (f r) → ∀ t ∈ J.inner, P t (f t)

/-- Integration on the entire open rectangle with an invariant constraint.
Curvature only needs to annihilate the admissible vectors. -/
theorem Square.constrained [CompleteSpace E] (h : Square J K A B Ay Bx)
    (P : ℝ → ℝ → E → Prop)
    (hl : ∀ s ∈ K.inner, Carries J (fun r => A r s) (fun r => P r s))
    (hr : ∀ r ∈ J.inner, Carries K (B r) (P r))
    (hk : ∀ r ∈ J.inner, ∀ s ∈ K.inner, ∀ v : E, P r s v → Compatible A B Ay Bx r s v)
    (hx : x ∈ J.inner) (hy : y ∈ K.inner) (z : E) (hz : P x y z) :
    ∃ u : ℝ → ℝ → E, u x y = z ∧ Horizontal J K A B u ∧
      ∀ r ∈ J.inner, ∀ s ∈ K.inner, P r s (u r s) := by
  obtain ⟨w,hw,hx'⟩ := h.initial (J.inner_subset hx) (K.inner_subset hy) z
  obtain ⟨f,hf,hc,he⟩ := h.evolve (K.inner_subset hy) w
  let u := fun r s => J.get r (f s)
  have heq : u x y = z := by simp only [u,hf,hw]
  have hd (r) (h₁ : r ∈ J.inner) : J.slope r (f y) = A r y (u r y) := by
    unfold u
    rw [hf]
    exact hx' r (J.inner_subset h₁)
  have dv (r) (h₁ : r ∈ J.inner) (s) (h₂ : s ∈ K.inner) :
      HasDerivAt (u r) (B r s (u r s)) s :=
    h.value (J.inner_subset h₁) h₂ (he _ h₂)
  have h₀ := hl y hy (fun r => u r y)
    (fun r h₁ => (J.derivative (f y) h₁).congr_deriv (hd r h₁)) x hx (heq.symm ▸ hz)
  have hp (r) (h₁ : r ∈ J.inner) := hr r h₁ (u r) (dv r h₁) y hy (h₀ _ h₁)
  refine ⟨u,heq,⟨fun _ _ _ ht => curve_cont f hc ht _,?_,dv⟩,hp⟩
  intro r h₁ s h₂
  have hf₀ := h.propagate h₁ hy he (fun t ht => hk _ h₁ _ ht _ (hp r h₁ t ht)) (hd _ h₁)
  exact (J.derivative (f s) h₁).congr_deriv (hf₀ s h₂)

/-- With zero curvature the entire state space is admissible. -/
theorem Square.integrate [CompleteSpace E] (h : Square J K A B Ay Bx)
    (hk : ∀ r ∈ J.inner, ∀ s ∈ K.inner, ∀ v : E, Compatible A B Ay Bx r s v)
    (hx : x ∈ J.inner) (hy : y ∈ K.inner) (z : E) :
    ∃ u : ℝ → ℝ → E, u x y = z ∧ Horizontal J K A B u := by
  obtain ⟨u,hu,hv,_⟩ := h.constrained (fun _ _ _ => True)
    (fun _ _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ => trivial)
    (fun _ h₁ _ h₂ _ _ => hk _ h₁ _ h₂ _) hx hy z trivial
  exact ⟨u,hu,hv⟩

end Frobenius
end Heat.Flows
