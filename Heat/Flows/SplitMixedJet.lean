module

public import Heat.Flows.SplitScalar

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

variable {a b : ℝ → ℝ} {c d k s : ℝ}


def diagonals (a b : ℝ → ℝ) (z : Labels) : Point := ![a (z 0),0,b (z 1)]
def cross : Point := ![0,1,0]

lemma mixed_first {w v : ℝ → ℝ} (hw : AnalyticAt ℝ w (z 0)) (hv : AnalyticAt ℝ v (z 1)) :
    step e₁ (fun y : Labels => w (y 0)+v (y 1)) z = deriv w (z 0) ∧
      step e₂ (fun y : Labels => w (y 0)+v (y 1)) z = deriv v (z 1) := by
  simp only [step_add _ (analytic_scalar 0 hw) (analytic_scalar 1 hv),
    step_pure _ _ hw,step_pure _ _ hv,e₁,e₂,Matrix.cons_val,
    mul_zero,add_zero,zero_add,mul_one,and_self]

lemma mixed_action (a b : ℝ → ℝ) (c d : ℝ)
    (hw : AnalyticAt ℝ (W t) (z 0)) (hv : AnalyticAt ℝ (V t) (z 1)) :
    normal (mixed W V t) z ⬝ᵥ cross = 0 ∧
    normal (mixed W V t) z ⬝ᵥ diagonals a b z + fderiv ℝ (mixed W V t) z ![c,d] =
      L a c (W t) (z 0) + L b d (V t) (z 1) := by
  have ha : AnalyticAt ℝ (mixed W V t) z := (analytic_scalar 0 hw).add (analytic_scalar 1 hv)
  have he : step e₁ (mixed W V t) =ᶠ[𝓝 z] fun y => deriv (W t) (y 0) := by
    filter_upwards [(continuous_apply 0).continuousAt.eventually hw.eventually_analyticAt,
      (continuous_apply 1).continuousAt.eventually hv.eventually_analyticAt] with y hy hz
    exact (mixed_first hy hz).1
  have he' : step e₂ (mixed W V t) =ᶠ[𝓝 z] fun y => deriv (V t) (y 1) := by
    filter_upwards [(continuous_apply 0).continuousAt.eventually hw.eventually_analyticAt,
      (continuous_apply 1).continuousAt.eventually hv.eventually_analyticAt] with y hy hz
    exact (mixed_first hy hz).2
  have hl : fderiv ℝ (mixed W V t) z ![c,d] = c * deriv (W t) (z 0)+d * deriv (V t) (z 1) := by
    rw [linear_eval]
    change c*step e₁ (mixed W V t) z+d*step e₂ (mixed W V t) z = _
    rw [he.self_of_nhds,he'.self_of_nhds]
  rw [normal_steps ha,hl,step_eq _ he,step_eq _ he',step_eq _ he',
    step_pure _ _ hw.deriv,step_pure _ _ hv.deriv,step_pure _ _ hv.deriv]
  simp only [cross,diagonals,dot₃,Matrix.cons_val,L,e₁,e₂]
  constructor <;> ring

end Split
end Heat.Flows
