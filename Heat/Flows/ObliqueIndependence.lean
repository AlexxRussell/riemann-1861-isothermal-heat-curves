module

public import Heat.Flows.ObliqueMetric

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Transnormal
open Quadratic Thermal Bivariate Split FiniteHeat Heat.Helmholtz
open scoped ContDiff

variable {B U : Set Point} {a b f : Scalar} {x : Point} {I J : Set ℝ} {u : ℝ → Scalar}
    {E : Point → Point → Prop} {A : Labels → Point} {W : Labels → Labels}
    {p : Labels} {F : Labels → ℝ} {t s : ℝ} {L M : ℝ → ℝ → ℝ}

namespace Circular
open Heat.Weighted Surface
variable {k l : ℝ} {C D : Labels → ℝ} {c d : ℝ → ℝ} {y : Point}

namespace Oblique
variable {α β γ δ ρ σ τ : ℝ} {θ : Scalar}
  {P Q T G H : ℝ → ℝ}

variable {R : Placement} {o : Point}
open Heat.Helmholtz.Fiber.Envelope

namespace Placement

variable (hr : 0 < ρ) (hc : ρ ≤ r (R.project o)) (hx : x ∈ ball o ρ)
include hr hc hx

lemma angle_independent (hu : 0 < r x) : regular r (R.angle o) x := by
  have hp := (R.project_branch hr hc).away _ (R.project_ball hx)
  have hn : gradient r x ≠ 0 := by
    intro e
    have hh := Polar.radius_unit hu
    rw [e,zero_dotProduct] at hh
    exact zero_ne_one hh
  intro he
  obtain ⟨v,hv⟩ := Heat.Helmholtz.parallel he hn
  have hz := congrFun hv 2
  rw [angle_grad hr hc hx,Polar.grad_radius hu] at hz
  simp [up,dir,hp.ne'] at hz
  have hm := angle_product hr hc hx hu
  rw [hz,zero_mul,zero_div,hv,dotProduct_smul,Polar.radius_unit hu,smul_eq_mul,mul_one] at hm
  have hh := angle_norm hr hc hx
  rw [hv,hm,zero_smul,zero_dotProduct] at hh
  exact (by positivity : 0 < 1/(r (R.project x))^2).ne hh

lemma angle_gram (hu : 0 < r x) :
    gram r (R.angle o) x = Crossed.metric (pair r (R.angle o) x) +
      (1 / r (R.project x)^2) • vertical (pair r (R.angle o) x) := by
  rw [gram,Polar.radius_unit hu,angle_product hr hc hx hu,angle_norm hr hc hx]
  funext i
  fin_cases i <;> simp [Crossed.metric,vertical,Split.last,pair]

end Placement

end Oblique
end Circular
end Transnormal
end Heat.Flows
