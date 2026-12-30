module

public import Heat.Helmholtz.ConicSchwarz

@[expose] public section

/-! Pull back rank-one graph data to the analytic germ ring. -/

noncomputable section
namespace Heat.Helmholtz.Conic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line


open Bivariate (step step_analytic step_second)
variable {a b : Scalar} {p : Point} {F : Labels → ℝ} {v w : Labels}

lemma gradient_visible (ha : AnalyticAt ℝ a p) (hb : AnalyticAt ℝ b p) (hr : regular a b p)
    (hf : AnalyticAt ℝ F (pair a b p)) (hn : fderiv ℝ F (pair a b p) ≠ 0) :
    gradient (F ∘ pair a b) p ≠ 0 := by
  intro hz
  have h := hf.comp (Null.ana_pair ha hb)
  rcases Symbol.visible ha hb hr hf hn with hh|hh <;>
    simp [D_grad _ h,hz] at hh

lemma regular_at {f : Scalar} (hf : AnalyticAt ℝ f p) (hn : gradient f p ≠ 0) :
    RegularGerm (Null.atPoint hf) := by
  unfold RegularGerm
  rw [grad_at]
  by_contra! h
  apply hn
  funext i
  simpa only [pack,evaluate_at,Pi.zero_apply] using h i

lemma slope_pull (h : Symbol.Moving F v w (pair a b p))
    (ha : AnalyticAt ℝ a p) (hb : AnalyticAt ℝ b p)
    (hf : AnalyticAt ℝ F (pair a b p)) :
    let hp := Null.ana_pair ha hb
    Line.grad (Null.atPoint ((step_analytic hf w).comp hp)) =
      Null.atPoint ((h.analytic hf).comp hp) • Line.grad (Null.atPoint ((step_analytic hf v).comp hp)) := by
  dsimp only
  funext i
  have hp := Null.ana_pair ha hb
  apply (eq_iff (anaD ((step_analytic hf w).comp hp) (axis i))
    (((h.analytic hf).comp hp).mul (anaD ((step_analytic hf v).comp hp) (axis i)))).mpr
  filter_upwards [ha.eventually_analyticAt,hb.eventually_analyticAt,
    hp.continuousAt.eventually (h.depends hf),
    hp.continuousAt.eventually hf.eventually_analyticAt] with x ha hb hd hf
  simp only [Pi.mul_apply,Symbol.d_pair ha hb (step_analytic hf w),
    Symbol.d_pair ha hb (step_analytic hf v),hd.1,hd.2,Function.comp_apply]
  ring

lemma pulled_ratio (h : Symbol.Moving F v w (pair a b p))
    (ha : AnalyticAt ℝ a p) (hb : AnalyticAt ℝ b p) (hr : regular a b p)
    (hf : AnalyticAt ℝ F (pair a b p)) :
    let hp := Null.ana_pair ha hb
    ∃ χ : germs p, Line.grad (Null.atPoint ((h.analytic hf).comp hp)) =
      χ • Line.grad (Null.atPoint ((step_analytic hf v).comp hp)) ∧ ev χ ≠ 0 := by
  have hp := Null.ana_pair ha hb
  have hm := regular_at ((step_analytic hf v).comp hp)
    (gradient_visible ha hb hr (step_analytic hf v) h.first_ne)
  obtain ⟨χ,hχ⟩ := parallel_grad hm (slope_pull h ha hb hf)
  refine ⟨χ,hχ,?_⟩
  obtain ⟨i,hi⟩ := regular_at ((h.analytic hf).comp hp)
    (gradient_visible ha hb hr (h.analytic hf) h.varies)
  intro hz
  have he : evaluate p χ = 0 := by simpa [ev] using hz
  exact hi (by rw [hχ,Pi.smul_apply,smul_eq_mul,map_mul,he,zero_mul])

end Heat.Helmholtz.Conic
