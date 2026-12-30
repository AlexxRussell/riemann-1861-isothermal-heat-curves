module

public import Heat.Flows.ShearGaugeLocal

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

/-- Equation in the original radial coordinate, with no quotient by
the axial velocity. -/
def Identity (r : Scalar) (a : ℝ → ℝ) (k : ℝ) (x : Point) :=
  a (r x) * (laplacian r x + k*a (r x)) = (deriv a (r x) + k)*speed r x

lemma transport_identity (hr : AnalyticAt ℝ r x)
    (ho : IsOpen (r '' U)) (hx : x ∈ U) (ha : AnalyticAt ℝ a (r x))
    (H : Clock a F (r '' U))
    (he : laplacian (F ∘ r) x = k * (speed (F ∘ r) x - 1)) :
    Identity r a k x := by
  have hy := mem_image_of_mem r hx
  have h₀ := H.velocity _ hy
  have h₁ := H.second ho hy ha
  rw [H.metric hx hr,H.lap hx hr] at he
  unfold Identity
  linear_combination
    a (r x)^2 * he - a (r x) * speed r x * h₁ +
    ((k * (deriv F (r x)*a (r x)+1) + deriv a (r x)) * speed r x -
      a (r x) * laplacian r x) * h₀

end Directed
end Spatial
end Moving
end Heat.Flows
