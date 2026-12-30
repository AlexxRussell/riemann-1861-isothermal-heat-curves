module

public import Heat.Flows.ShearContinueAnalytic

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

lemma profile (he : ∀ y ∈ B, Identity r a k y) (hx : x ∈ B) :
    a (r x)*coefficient r a k x = deriv a (r x)+k := by
  rw [coefficient,← mul_div_assoc,div_eq_iff (h.speed_ne hx)]
  exact he _ hx

lemma representation (he : ∀ y ∈ B, Identity r a k y) (hx : x ∈ B)
    (hn : a (r x) ≠ 0) :
    ∃ c : ℝ → ℝ, AnalyticAt ℝ c (r x) ∧ coefficient r a k =ᶠ[𝓝 x] c ∘ r := by
  have ha := h.left _ (mem_image_of_mem _ hx)
  refine ⟨fun t => (deriv a t+k)/a t,(ha.deriv.add analyticAt_const).div ha hn,?_⟩
  filter_upwards [h.dom.eventually_mem hx,(h.ana_a hx).continuousAt.eventually_ne hn]
    with y hy hy'
  exact (eq_div_iff (show a (r y) ≠ 0 from hy')).mpr
    ((mul_comm _ _).trans (h.profile he hy))

omit h in
lemma of_profile (hr : AnalyticAt ℝ r x) (hC : AnalyticAt ℝ C (r x))
    (he : f =ᶠ[𝓝 x] C ∘ r) : Heat.Helmholtz.tangent r f x = 0 := by
  rw [Heat.Helmholtz.tangent,grad_congr he,
    Weighted.grad_scalar hr.differentiableAt hC.differentiableAt,map_smul,cross_self,smul_zero]

end Directed
end Spatial
end Moving
end Heat.Flows
