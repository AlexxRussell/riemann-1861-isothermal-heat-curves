module

public import Heat.Flows.SplitAffine

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Split
open Quadratic Thermal Bivariate
open scoped ContDiff

variable {U : Set Labels} {I : Set ℝ} {F G : Profile} {f g : Labels → ℝ}
    {z : Labels} {i j : Fin 2} {t r : ℝ} {J : Set ℝ} {W V : ℝ → ℝ → ℝ}


variable {w v : ℝ → ℝ}

lemma affine_first (hw : AnalyticAt ℝ w (z 0)) (hv : AnalyticAt ℝ v (z 0)) :
    step e₁ (fun y : Labels => w (y 0)+y 1*v (y 0)) z = deriv w (z 0)+z 1*deriv v (z 0) ∧
    step e₂ (fun y : Labels => w (y 0)+y 1*v (y 0)) z = v (z 0) := by
  have hy : AnalyticAt ℝ (fun z : Labels => z 1) z := pick_analytic 1 z
  have ha : AnalyticAt ℝ (fun y : Labels => y 1*v (y 0)) z :=
    hy.mul (analytic_scalar 0 hv)
  simp only [step_add _ (analytic_scalar 0 hw) ha,step_mul _ hy (analytic_scalar 0 hv),
    step_pure _ _ hw,step_pure _ _ hv,step_pick,e₁,e₂,Matrix.cons_val,
    mul_zero,add_zero,zero_add,mul_one,and_self]

theorem affine_jet (hw : AnalyticAt ℝ w (z 0)) (hv : AnalyticAt ℝ v (z 0)) (r s : ℝ) :
    let L := fun y : Labels => w (y 0)+y 1*v (y 0)
    normal L z = ![deriv (deriv w) (z 0)+z 1*deriv (deriv v) (z 0),2*deriv v (z 0),0] ∧
      fderiv ℝ L z ![r,s] = r*(deriv w (z 0)+z 1*deriv v (z 0))+s*v (z 0) := by
  intro L
  have ha : AnalyticAt ℝ L z :=
    (analytic_scalar 0 hw).add ((pick_analytic 1 z).mul (analytic_scalar 0 hv))
  have he : step e₁ L =ᶠ[𝓝 z] fun y => deriv w (y 0)+y 1*deriv v (y 0) := by
    filter_upwards [(continuous_apply 0).continuousAt.eventually hw.eventually_analyticAt,
      (continuous_apply 0).continuousAt.eventually hv.eventually_analyticAt] with y hy hz
    exact (affine_first hy hz).1
  have he' : step e₂ L =ᶠ[𝓝 z] fun y => v (y 0) := by
    filter_upwards [(continuous_apply 0).continuousAt.eventually hw.eventually_analyticAt,
      (continuous_apply 0).continuousAt.eventually hv.eventually_analyticAt] with y hy hz
    exact (affine_first hy hz).2
  constructor
  · rw [normal_steps ha,step_eq _ he,step_eq _ he',step_eq _ he',
      (affine_first hw.deriv hv.deriv).1,step_pure _ _ hv,step_pure _ _ hv]
    simp [e₁,e₂]
  rw [linear_eval]
  change r * step e₁ L z + s * step e₂ L z = _
  rw [he.self_of_nhds,he'.self_of_nhds]

end Split
end Heat.Flows
