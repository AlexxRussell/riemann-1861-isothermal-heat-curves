module

public import Heat.Flows.ShearActionDifferential

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed

namespace Spatial
open Heat.Helmholtz FiniteHeat
open Heat.Helmholtz.Null (germ germ_eq germ_ne germ_zero germ_add germ_mul Frac)
variable {o : Point} {r s f g q c : Scalar} {B U : Set Point} {I : Set ℝ} {u : ℝ → Scalar}

open Transnormal
namespace Projects
variable {A : Labels → Point} {W V : Labels → Labels} {v : Point}

variable (h : LineChart B r s A vertical W V)
include h

lemma profiles (hx : o ∈ B) (ha : AnalyticAt ℝ f o) (hf : basicOnArcs r s B f) :
    ∃ p q : Labels → ℝ, ∀ᶠ y in 𝓝 o, gradient f y =
      p (pair r s y) • gradient r y + q (pair r s y) • gradient s y := by
  obtain ⟨F,hF,he⟩ := analytic_factor h.dom hx (h.first _ hx) (h.second _ hx) (h.reg _ hx) ha hf
  refine ⟨fun z => fderiv ℝ F z e₁,fun z => fderiv ℝ F z e₂,?_⟩
  filter_upwards [h.dom.eventually_mem hx,eventually_eventually_nhds.mpr he,
    (Vertical.labels h hx).continuousAt.eventually hF.eventually_analyticAt] with y hy he' hy'
  rw [grad_congr (show f =ᶠ[𝓝 y] F ∘ pair r s from he')]
  exact grad_chain (h.first _ hy).differentiableAt (h.second _ hy).differentiableAt
    (show AnalyticAt ℝ F (pair r s y) from hy').differentiableAt

omit h in
lemma basic₁ : basicOnArcs r s B r :=
  fun _ _ _ hx _ hy => (on_arc hx).2.1.trans (on_arc hy).2.1.symm

omit h in
lemma basic₂ : basicOnArcs r s B s :=
  fun _ _ _ hx _ hy => (on_arc hx).2.2.trans (on_arc hy).2.2.symm

end Projects
end Spatial
end Moving
end Heat.Flows
