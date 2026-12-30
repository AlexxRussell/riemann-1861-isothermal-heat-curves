module

public import Heat.Flows.ObliquePlanar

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

lemma harmonic : laplacian (R.angle o) x = 0 := by
  have hf := planar_analytic hr hc hx
  have hp : AnalyticAt ℝ (planar (R.project o))
      (pair Heat.Weighted.X Polar.second (R.project x)) := hf
  have hh := (R.project_branch hr hc).harmonic (R.project_ball hx)
  have h₁ : ContDiffAt ℝ 2 Heat.Weighted.X (R.project x) := by unfold Heat.Weighted.X; fun_prop
  have h₂ : ContDiffAt ℝ 2 Polar.second (R.project x) := by unfold Polar.second; fun_prop
  rw [← planar_eq,lap_chain h₁ h₂ hp.contDiffAt] at hh
  rw [angle,lap_chain (R.z_analytic x).contDiffAt (R.lat_analytic x).contDiffAt hf.contDiffAt,
    projected_gram,projected_drift]
  exact hh

lemma angle_grad : gradient (R.angle o) x =
    (-sin (R.angle o x) / r (R.project x)) • up +
      (cos (R.angle o x) / r (R.project x)) • R.dir := by
  have hf := planar_analytic hr hc hx
  have hp : AnalyticAt ℝ (planar (R.project o))
      (pair Heat.Weighted.X Polar.second (R.project x)) := hf
  have hh := (R.project_branch hr hc).grad (R.project_ball hx)
  have h₁ : DifferentiableAt ℝ Heat.Weighted.X (R.project x) := by unfold Heat.Weighted.X; fun_prop
  have h₂ : DifferentiableAt ℝ Polar.second (R.project x) := by unfold Polar.second; fun_prop
  conv_lhs at hh => rw [← planar_eq,grad_chain h₁ h₂ hp.differentiableAt,x_grad,Polar.second_grad]
  have hu := congrFun hh 0
  have hv := congrFun hh 1
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,cons_val,mul_one,mul_zero,add_zero,
    zero_add] at hu hv
  rw [angle_apply,← hu,← hv,angle,grad_chain (R.z_analytic x).differentiableAt
    (R.lat_analytic x).differentiableAt hf.differentiableAt,z_grad,lat_grad]
  rfl

end Placement

end Oblique
end Circular
end Transnormal
end Heat.Flows
