module

public import Heat.Flows.ShearContinueProfile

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

open Transnormal Quadratic
variable {A : Labels → Point} {W V : Labels → Labels} {v : Point}
  {a b : ℝ → ℝ} {x y p : Point} {ρ : ℝ}

namespace Directed
variable {F G : ℝ → ℝ} {J : Set ℝ} {t k : ℝ}

variable {δ d l : ℝ} {C D : ℝ → ℝ}

variable (h : Directed B r s A W V a b)
include h

lemma tangent_zero (hc : IsPreconnected B) (he : ∀ y ∈ B, Identity r a k y) :
    ∀ y ∈ B, Heat.Helmholtz.tangent r (coefficient r a k) y = 0 := by
  obtain ⟨x,hx,hx',_⟩ := h.active
  obtain ⟨C,hC,hf⟩ := h.representation he hx hx'
  have ht : AnalyticOnNhd ℝ (Heat.Helmholtz.tangent r (coefficient r a k)) B :=
    fun _ hy => anaTangent (h.first _ hy) (h.ana_coefficient k hy)
  have hz : Heat.Helmholtz.tangent r (coefficient r a k) =ᶠ[𝓝 x] 0 := by
    filter_upwards [h.dom.eventually_mem hx,eventually_eventually_nhds.mpr hf,
      (h.first _ hx).continuousAt.eventually hC.eventually_analyticAt] with y hy hy' hy''
    exact of_profile (h.first _ hy) hy'' hy'
  exact fun _ hy => ht.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc hx hz hy

end Directed
end Spatial
end Moving
end Heat.Flows
