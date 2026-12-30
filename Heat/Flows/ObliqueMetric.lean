module

public import Heat.Flows.ObliqueMoved
public import Heat.Flows.CrossedSpanning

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

lemma angle_norm : gradient (R.angle o) x ⬝ᵥ gradient (R.angle o) x =
    1 / r (R.project x)^2 := by
  have hu : up ⬝ᵥ up = 1 := by simp [up]
  have hw : up ⬝ᵥ R.dir = 0 := (dotProduct_comm _ _).trans R.perpendicular
  rw [angle_grad hr hc hx]
  simp only [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    hu,hw,dir_unit,perpendicular,mul_zero,zero_add,add_zero,mul_one]
  have hp := (R.project_branch hr hc).away _ (R.project_ball hx)
  field_simp
  linarith only [sin_sq_add_cos_sq (R.angle o x)]

lemma angle_product (hu : 0 < r x) : gradient r x ⬝ᵥ gradient (R.angle o) x =
    sin (R.angle o x) * cos (R.angle o x) / r x := by
  have hv : gradient r x ⬝ᵥ up = 0 := by simp [Polar.grad_radius hu,up]
  have hw : gradient r x ⬝ᵥ R.dir = R.lat x / r x := by
    rw [Polar.grad_radius hu,dir,dot₃,lat,horizontal]
    simp only [cons_val]
    ring
  have hp := (R.project_branch hr hc).away _ (R.project_ball hx)
  have he : r (R.project x) * sin (R.angle o x) = R.lat x :=
    (R.project_branch hr hc).y _ (R.project_ball hx)
  rw [angle_grad hr hc hx,dotProduct_add,dotProduct_smul,dotProduct_smul,hv,hw,← he]
  simp only [smul_eq_mul,mul_zero,zero_add]
  field_simp

lemma angle_drift (hu : 0 < r x) :
    Heat.Flows.drift r (R.angle o) x = Crossed.driftField (pair r (R.angle o) x) := by
  rw [Heat.Flows.drift,pair,Polar.lap_radius hu,harmonic hr hc hx]
  rfl

end Placement

end Oblique
end Circular
end Transnormal
end Heat.Flows
