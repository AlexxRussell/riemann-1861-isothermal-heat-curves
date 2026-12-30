module

public import Heat.Helmholtz.NullLine
public import Heat.Helmholtz.CubicForms

@[expose] public section

/-! The invertible Hessian of the cubic profile. -/

noncomputable section
namespace Heat.Helmholtz.Null
open Flows Real Matrix Set Filter
open scoped Topology ContDiff Matrix


open Complex
open scoped ComplexConjugate
open Bivariate (step step_analytic step_second)


open Hol Hol.Cube

def cubicGraph (y : Labels) := relation (y 0) (y 1)

lemma label_coord_ana (y : Labels) (i : Fin 2) : AnalyticAt ℝ (fun z : Labels => z i) y :=
  (ContinuousLinearMap.proj i : Labels →L[ℝ] ℝ).analyticAt y

lemma cubicGraph_ana (y : Labels) : AnalyticAt ℝ cubicGraph y :=
  ((analyticAt_const.mul (label_coord_ana y 0)).mul (label_coord_ana y 1)).sub
    (analyticAt_const.mul ((label_coord_ana y 0).pow 3))

lemma step_line {F : Labels → ℝ} {y : Labels} (h : AnalyticAt ℝ F y) (v : Labels) :
    HasDerivAt (fun t : ℝ => F (y+t • v)) (step v F y) 0 := by
  have hd := ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add y
  rw [one_smul] at hd
  have hf : DifferentiableAt ℝ F (y + (0:ℝ) • v) := by simpa using h.differentiableAt
  simpa only [Function.comp_def,zero_smul,add_zero,step] using
    hf.hasFDerivAt.comp_hasDerivAt 0 hd

lemma cubic_first : step e₁ cubicGraph = fun y => 2*y 1 - 4*(y 0)^2 := by
  funext y
  apply (step_line (cubicGraph_ana y) e₁).unique
  simp only [cubicGraph,relation,Pi.add_apply,Pi.smul_apply,smul_eq_mul,e₁,Matrix.cons_val]
  compute_derivative

lemma cubic_second : step e₂ cubicGraph = fun y => 2*y 0 := by
  funext y
  apply (step_line (cubicGraph_ana y) e₂).unique
  simp only [cubicGraph,relation,Pi.add_apply,Pi.smul_apply,smul_eq_mul,e₂,Matrix.cons_val]
  compute_derivative

lemma cubic_hess (y : Labels) :
    Hess cubicGraph y e₁ e₁ = -8*y 0 ∧ Hess cubicGraph y e₁ e₂ = 2 ∧
      Hess cubicGraph y e₂ e₂ = 0 := by
  have ha := cubicGraph_ana y
  have h₁ := step_analytic ha e₁
  have h₂ := step_analytic ha e₂
  rw [cubic_first] at h₁
  rw [cubic_second] at h₂
  rw [← step_second _ _ ha,← step_second _ _ ha,← step_second _ _ ha,cubic_first,cubic_second]
  refine ⟨(step_line h₁ e₁).unique ?_,(step_line h₂ e₁).unique ?_,(step_line h₂ e₂).unique ?_⟩
  all_goals
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,e₁,e₂,Matrix.cons_val]
    compute_derivative

lemma cubic_det (y : Labels) : detH cubicGraph y = -4 := by
  obtain ⟨hp,hq,hr⟩ := cubic_hess y
  rw [detH,hp,hq,hr]
  ring

end Heat.Helmholtz.Null
