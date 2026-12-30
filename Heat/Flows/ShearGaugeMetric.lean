module

public import Heat.Flows.ShearGaugeDerivative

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

namespace Clock
variable (H : Clock a F (r '' B))
include H

lemma comp (hx : x ∈ B) (hr : AnalyticAt ℝ r x) :
    AnalyticAt ℝ (F ∘ r) x := (H.analytic _ (mem_image_of_mem _ hx)).comp hr

lemma gradient_eq (hx : x ∈ B) (hr : AnalyticAt ℝ r x) :
    gradient (F ∘ r) x = deriv F (r x) • gradient r x :=
  Weighted.grad_scalar hr.differentiableAt
    (H.analytic _ (mem_image_of_mem _ hx)).differentiableAt

lemma axis (hx : x ∈ B) (hr : AnalyticAt ℝ r x) (he : gradient r x 2 = a (r x)) :
    gradient (F ∘ r) x 2 = 1 := by
  rw [H.gradient_eq hx hr,Pi.smul_apply,smul_eq_mul,he]
  exact H.velocity _ (mem_image_of_mem _ hx)

lemma metric (hx : x ∈ B) (hr : AnalyticAt ℝ r x) :
    speed (F ∘ r) x = deriv F (r x)^2 * speed r x := by
  rw [speed,speed,H.gradient_eq hx hr,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,smul_eq_mul,pow_two,mul_assoc]

lemma lap (hx : x ∈ B) (hr : AnalyticAt ℝ r x) :
    laplacian (F ∘ r) x = deriv (deriv F) (r x)*speed r x+deriv F (r x)*laplacian r x :=
  Weighted.lap_scalar hr.contDiffAt (H.analytic _ (mem_image_of_mem _ hx)).contDiffAt

end Clock

end Directed
end Spatial
end Moving
end Heat.Flows
