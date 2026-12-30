module

public import Heat.Helmholtz.NullModes

@[expose] public section

/-! The graph F(u,v)=γuv and its constant null-line equations. -/

noncomputable section
namespace Heat.Helmholtz.Null
open Flows Real Matrix Set Filter
open scoped Topology ContDiff Matrix


open Complex
open scoped ComplexConjugate
open Bivariate (step step_analytic step_second)


open Hol

variable {x : Point} {a b c : Scalar} {B : Set Point} {α β d γ : ℝ} {h : ℂ → ℂ}

def graph (γ : ℝ) (y : Labels) := γ*y 0*y 1

lemma label_analytic (i : Fin 2) (y : Labels) : AnalyticAt ℝ (fun z : Labels => z i) y :=
  (ContinuousLinearMap.proj i : Labels →L[ℝ] ℝ).analyticAt y

lemma graph_analytic (γ : ℝ) (y : Labels) : AnalyticAt ℝ (graph γ) y :=
  (analyticAt_const.mul (label_analytic 0 y)).mul (label_analytic 1 y)

lemma step_linear (γ : ℝ) (i : Fin 2) (v y : Labels) :
    step v (fun z : Labels => γ*z i) y = γ*v i := by
  have hh := (hasFDerivAt_apply (𝕜 := ℝ) i y).const_mul γ
  rw [step,hh.fderiv]
  rfl

lemma step_graph (γ : ℝ) (v y : Labels) :
    step v (graph γ) y = γ*v 0*y 1 + γ*y 0*v 1 := by
  have ha : DifferentiableAt ℝ (fun z : Labels => γ*z 0) y :=
    (label_analytic 0 y).differentiableAt.const_mul γ
  have hb := (label_analytic 1 y).differentiableAt
  change fderiv ℝ ((fun z : Labels => γ*z 0)*(fun z : Labels => z 1)) y v = _
  rw [fderiv_mul ha hb]
  have hh := step_linear γ 0 v y
  unfold step at hh
  rw [(hasFDerivAt_apply (𝕜 := ℝ) 1 y).fderiv]
  change γ*y 0*v 1 + y 1*fderiv ℝ (fun z : Labels => γ*z 0) y v = _
  rw [hh]
  ring

lemma graph_first (γ : ℝ) : step e₁ (graph γ) = fun y => γ*y 1 := by
  funext y
  simp [step_graph,e₁]

lemma graph_second (γ : ℝ) : step e₂ (graph γ) = fun y => γ*y 0 := by
  funext y
  simp [step_graph,e₂]

lemma graph_hess (γ : ℝ) (y : Labels) :
    Hess (graph γ) y e₁ e₁ = 0 ∧ Hess (graph γ) y e₁ e₂ = γ ∧ Hess (graph γ) y e₂ e₂ = 0 := by
  have ha := graph_analytic γ y
  rw [← step_second _ _ ha,← step_second _ _ ha,← step_second _ _ ha,
    graph_first,graph_second,step_linear,step_linear,step_linear]
  simp [e₁,e₂]

end Heat.Helmholtz.Null
