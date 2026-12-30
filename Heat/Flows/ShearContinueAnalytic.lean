module

public import Heat.Flows.ShearContinueIdentity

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

def coefficient (r : Scalar) (a : ℝ → ℝ) (k : ℝ) : Scalar :=
  fun y => (laplacian r y + k*a (r y)) / speed r y

variable (h : Directed B r s A W V a b)
include h


lemma ana_a (hx : x ∈ B) : AnalyticAt ℝ (a ∘ r) x :=
  (h.left _ (mem_image_of_mem _ hx)).comp (h.first _ hx)

lemma speed_ne (hx : x ∈ B) : speed r x ≠ 0 := dot_ne (h.first_ne hx)

lemma ana_coefficient (k : ℝ) (hx : x ∈ B) :
    AnalyticAt ℝ (coefficient r a k) x :=
  anaDiv ((Fiber.anaLap (h.first _ hx)).add (analyticAt_const.mul (h.ana_a hx)))
    (speed_analytic (h.first _ hx)) (h.speed_ne hx)

lemma identity (hc : IsPreconnected B) (ho : IsOpen U) (hs : U ⊆ B) (hx : x ∈ U)
    (he : ∀ y ∈ U, Identity r a k y) : ∀ y ∈ B, Identity r a k y := by
  have hl : AnalyticOnNhd ℝ (fun y => a (r y)*(laplacian r y+k*a (r y))) B :=
    fun _ hy => (h.ana_a hy).mul
      ((Fiber.anaLap (h.first _ hy)).add (analyticAt_const.mul (h.ana_a hy)))
  have hr : AnalyticOnNhd ℝ (fun y => (deriv a (r y)+k)*speed r y) B :=
    fun _ hy => (((h.left _ (mem_image_of_mem _ hy)).deriv.comp (h.first _ hy)).add
      analyticAt_const).mul (speed_analytic (h.first _ hy))
  exact fun _ hy => TranslationODE.Spatial.extend_real hc hx ho hs hl hr
    (fun _ hz => he _ hz) hy

end Directed
end Spatial
end Moving
end Heat.Flows
