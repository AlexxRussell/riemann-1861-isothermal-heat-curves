module

public import Heat.Flows.TranslationPlaneSolution

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace TranslationODE
open Speed

variable {K : Type*} [Field K]
variable {r a b f g : K}

namespace Spatial
open Heat.Helmholtz FiniteHeat
open Heat.Helmholtz.Null (Frac germ germ_zero germ_eq)
open Moving.Spatial (space)
variable {B U : Set Point} {r s f g : Scalar} {o x : Point} {I : Set ℝ} {u : ℝ → Scalar}

/-- A translation-adapted chart in which the invariant second label
is the logarithm of the horizontal speed of the first. The two basic
quantities need only be constant along connected arcs. -/
structure Adapted (B : Set Point) (r s : Scalar) : Prop where
  dom : IsOpen B
  first : AnalyticOnNhd ℝ r B
  second : AnalyticOnNhd ℝ s B
  regular : ∀ y ∈ B, Heat.Flows.regular r s y
  translation : ∀ y ∈ B, gradient r y 2 = 1
  fixed : ∀ y ∈ B, gradient s y 2 = 0
  scale : ∀ y ∈ B, gradient r y ⬝ᵥ gradient r y = 1 + exp (s y)^2
  mix : basicOnArcs r s B (fun y => gradient r y ⬝ᵥ gradient s y)
  drift : basicOnArcs r s B (laplacian r)
  varies : ∀ U ⊆ B, IsOpen U → ∀ y ∈ U, arcRank r s U y = 2

namespace Adapted
variable (h : Adapted B r s)
include h

lemma different (hU : U ⊆ B) (ho : IsOpen U) (hx : o ∈ U) :
    ∃ y ∈ arc r s U o, Moving.Spatial.speed s y ≠ Moving.Spatial.speed s o := by
  by_contra! h₀
  have hg (y : Point) (hy : y ∈ arc r s U o) : gram r s y = gram r s o := by
    obtain ⟨hm,_,he⟩ := on_arc hy
    have hs : fibre r s U o ⊆ fibre r s B o := fun _ hz => ⟨hU hz.1,hz.2⟩
    have h₁ : gradient r y ⬝ᵥ gradient s y = gradient r o ⬝ᵥ gradient s o :=
      h.mix o (hU hx) y (connectedComponentIn_mono _ hs hy) o (mem_arc _ _ (hU hx))
    rw [gram,gram,h.scale _ (hU hm),h.scale _ (hU hx),he,h₁,
      show gradient s y ⬝ᵥ gradient s y = gradient s o ⬝ᵥ gradient s o from h₀ y hy]
  have hr : arcRank r s U o = 1 :=
    rankOn_one (fun y hy z hz => (hg y hy).trans (hg z hz).symm)
  have := h.varies U hU ho o hx
  omega

lemma distinct (hx : o ∈ B) : Snapshot.Distinct r s B o := by
  obtain ⟨y,hy,hn⟩ := h.different Subset.rfl h.dom hx
  refine ⟨y,hy,?_⟩
  rintro ⟨k,hk⟩
  have ht : 1+exp (s y)^2 = k*(1+exp (s o)^2) := by
    rw [← h.scale y (on_arc hy).1,← h.scale o hx]
    exact congrFun hk 0
  rw [(on_arc hy).2.2] at ht
  have hk' : k = 1 := mul_right_cancel₀ (show 1+exp (s o)^2 ≠ 0 by positivity)
    (ht.symm.trans (one_mul _).symm)
  rw [hk',one_smul] at hk
  exact hn (congrFun hk 2)

end Adapted
end Spatial

end TranslationODE
end Heat.Flows
