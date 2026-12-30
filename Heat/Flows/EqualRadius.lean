module

public import Heat.Flows.EqualSpeed

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace EqualMetric
open Snapshot Heat.Helmholtz Heat.Helmholtz.Fiber Quadratic Thermal FiniteHeat

variable {B : Set Point} {I : Set ℝ} {a b f g F G : Scalar} {x y d w : Point}


/-- A quadratic invariant with zero constant term in its squared-gradient law. -/
def rho (d w : Point) : Scalar := fun x => speed d w x * (w ⬝ᵥ w) - (d ⬝ᵥ w)^2

lemma rho_basic (h : Data B a b) (k : Axis B a b d w) (hw : w ≠ 0) :
    spatial B (fibres a b) (rho d w) := by
  refine ⟨fun x _ => anaSub (anaMul (analytic_speed _ _ _) analyticAt_const)
    analyticAt_const,?_⟩
  intro x hx y hy he
  unfold rho
  rw [(speed_basic h k hw).2 _ hx _ hy he]

lemma rho_ana (d w x : Point) : AnalyticAt ℝ (rho d w) x :=
  anaSub (anaMul (analytic_speed _ _ _) analyticAt_const) analyticAt_const

lemma rho_grad (d w : Point) : gradient (rho d w) = fun x => (2*(w ⬝ᵥ w)) • radius d w x := by
  funext x
  apply dotProduct_eq
  intro z
  have ha := analytic_speed d w x
  have hu : AnalyticAt ℝ (fun _ : Point => w ⬝ᵥ w) x := analyticAt_const
  have hv : AnalyticAt ℝ (fun _ : Point => (d ⬝ᵥ w)^2) x := analyticAt_const
  rw [← D_grad z (rho_ana d w x)]
  unfold rho
  rw [D_sub _ (anaMul ha hu) hv,D_mul _ ha hu,
    D_const,D_const,speed_deriv,smul_dotProduct,smul_eq_mul]
  ring

lemma rho_square (d w x : Point) :
    gradient (rho d w) x ⬝ᵥ gradient (rho d w) x = 4*(w ⬝ᵥ w)^2 * rho d w x := by
  rw [rho_grad,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,radius_norm,rho]
  ring

lemma diff_radius (d w x z : Point) :
    D z (gradient (rho d w)) x =
      (2*(w ⬝ᵥ w)) • ((w ⬝ᵥ w) • z - (z ⬝ᵥ w) • w) := by
  have ha : AnalyticAt ℝ (fun _ : Point => w) x := analyticAt_const
  have hu : AnalyticAt ℝ (fun _ : Point => 2*(w ⬝ᵥ w)) x := analyticAt_const
  have hv : AnalyticAt ℝ (radius d w) x := anaCross (anaMotion d w x) ha
  rw [rho_grad,D_smul _ hu hv,D_const,zero_smul,zero_add]
  unfold radius
  rw [D_cross _ (anaMotion d w x) ha,D_const,D_motion,cross_cross_eq_smul_sub_smul]
  simp

lemma rho_lap (d w x : Point) : laplacian (rho d w) x = 4*(w ⬝ᵥ w)^2 := by
  rw [lap_trace (rho_ana d w x)]
  simp only [diff_radius,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,dotProduct_comm (axis _),dot_axis]
  simp [axis,dot₃]
  ring

end EqualMetric
end Heat.Flows
