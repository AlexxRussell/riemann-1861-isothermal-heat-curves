module

public import Heat.Helmholtz.NullBridge
public import Heat.Flows.Bivariate

@[expose] public section

/-! An analytic graph supplies the gradient and Hessian germ equations. -/

noncomputable section
namespace Heat.Helmholtz.Null
open Flows Real Matrix Set Filter
open scoped Topology ContDiff Matrix


open Bivariate (step step_analytic step_second)

variable {o : Point} {a b c : Scalar} {F : Labels → ℝ}

lemma ana_pair (ha : AnalyticAt ℝ a o) (hb : AnalyticAt ℝ b o) :
    AnalyticAt ℝ (pair a b) o := by
  apply ContDiffAt.analyticAt
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · exact ha.contDiffAt
  exact hb.contDiffAt

abbrev base (ha : AnalyticAt ℝ a o) (hb : AnalyticAt ℝ b o) (hf : AnalyticAt ℝ F (pair a b o)) :=
  germ (hf.comp (ana_pair ha hb))

lemma base_deriv (ha : AnalyticAt ℝ a o) (hb : AnalyticAt ℝ b o) (hf : AnalyticAt ℝ F (pair a b o))
    (u : Point) :
    dir u (base ha hb hf) = base ha hb (step_analytic hf e₁)*dir u (germ ha) +
      base ha hb (step_analytic hf e₂)*dir u (germ hb) := by
  unfold base
  rw [dir_germ,dir_germ,dir_germ,germ_mul,germ_mul,germ_add,germ_eq]
  filter_upwards [ha.eventually_analyticAt,hb.eventually_analyticAt,
    (ana_pair ha hb).continuousAt.eventually hf.eventually_analyticAt] with x h₁ h₂ h₃
  simp only [Pi.add_apply,Pi.mul_apply,Function.comp_apply,step,D_grad _ h₁,D_grad _ h₂,
    D_grad _ (h₃.comp (ana_pair h₁ h₂)),grad_chain h₁.differentiableAt h₂.differentiableAt
      h₃.differentiableAt,add_dotProduct,smul_dotProduct,smul_eq_mul]

lemma base_transport (ha : AnalyticAt ℝ a o) (hb : AnalyticAt ℝ b o)
    (hf : AnalyticAt ℝ F (pair a b o)) : T (germ ha) (germ hb) (base ha hb hf) = 0 :=
  T_of (base_deriv ha hb hf)

lemma mixed_partials (ha : AnalyticAt ℝ a o) (hb : AnalyticAt ℝ b o)
    (hf : AnalyticAt ℝ F (pair a b o)) :
    base ha hb (step_analytic (step_analytic hf e₁) e₂) =
    base ha hb (step_analytic (step_analytic hf e₂) e₁) := by
  unfold base
  rw [germ_eq]
  filter_upwards [(ana_pair ha hb).continuousAt.eventually hf.eventually_analyticAt] with x hx
  simp only [Function.comp_apply,step_second _ _ hx]
  exact (hx.contDiffAt (n := 2) |>.isSymmSndFDerivAt (by simp)).eq e₂ e₁

def detH (F : Labels → ℝ) (y : Labels) :=
  Hess F y e₁ e₁*Hess F y e₂ e₂-(Hess F y e₁ e₂)^2

theorem profile_germ (ha : AnalyticAt ℝ a o) (hb : AnalyticAt ℝ b o) (hc : AnalyticAt ℝ c o)
    (hf : AnalyticAt ℝ F (pair a b o)) (he : c =ᶠ[𝓝 o] F ∘ pair a b)
    (hn : detH F (pair a b o) ≠ 0) :
    Profile (germ ha) (germ hb) (germ hc) (base ha hb (step_analytic hf e₁))
      (base ha hb (step_analytic hf e₂)) (base ha hb (step_analytic (step_analytic hf e₁) e₁))
      (base ha hb (step_analytic (step_analytic hf e₂) e₁))
      (base ha hb (step_analytic (step_analytic hf e₂) e₂)) := by
  refine ⟨?_,?_,base_deriv ha hb _,base_transport ha hb _,base_transport ha hb _,
    base_transport ha hb _,?_⟩
  · rw [show germ hc = base ha hb hf from (germ_eq hc _).mpr he]
    exact base_deriv ha hb hf
  · intro u
    rw [base_deriv,mixed_partials ha hb hf]
  unfold base
  rw [pow_two,germ_mul,germ_mul,germ_sub]
  apply germ_ne
  simpa only [detH,Pi.sub_apply,Pi.mul_apply,Function.comp_apply,step_second _ _ hf,pow_two] using hn

end Heat.Helmholtz.Null
