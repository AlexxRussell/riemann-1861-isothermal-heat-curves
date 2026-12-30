module

public import Heat.Helmholtz.LineContact

@[expose] public section

/-! The noncharacteristic graph condition is open and passes unchanged to stalks. -/

noncomputable section
namespace Heat.Helmholtz.Line
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)


open Complex
open Bivariate (step step_analytic)

variable {a b c m l : Scalar} {p u v : Point} {F : Labels → ℝ}

structure Chart (a b c m l : Scalar) (u v p : Point) : Prop where
  left : AnalyticAt ℝ m p
  right : AnalyticAt ℝ l p
  relation : ∀ᶠ x in 𝓝 p, gradient c x = m x • gradient a x + l x • gradient b x
  visible : Symbol.offHorizontal a b p u v
  det : Symbol.determinant u v m l p ≠ 0

lemma line_ana (h : AnalyticAt ℝ m p) (u v : Point) : AnalyticAt ℝ (Symbol.line u v m) p :=
  ((ofRealCLM.analyticAt _).comp (anaD h u)).add
    (analyticAt_const.mul ((ofRealCLM.analyticAt _).comp (anaD h v)))

lemma square_ana (h : AnalyticAt ℝ m p) (u v : Point) : AnalyticAt ℝ (Symbol.square u v m) p :=
  ((ofRealCLM.analyticAt _).comp
    ((anaD (anaD h u) u).sub (anaD (anaD h v) v))).add
    (analyticAt_const.mul ((ofRealCLM.analyticAt _).comp (anaD (anaD h u) v)))

lemma Chart.near (h : Chart a b c m l u v p) (ha : AnalyticAt ℝ a p) (hb : AnalyticAt ℝ b p) :
    ∀ᶠ x in 𝓝 p, Chart a b c m l u v x := by
  have hd : AnalyticAt ℝ (Symbol.determinant u v m l) p :=
    ((line_ana h.left u v).mul (square_ana h.right u v)).sub
      ((line_ana h.right u v).mul (square_ana h.left u v))
  have ht (w : Point) : AnalyticAt ℝ (fun x => ((tangent a b x ⬝ᵥ w:ℝ):ℂ)) p :=
    (ofRealCLM.analyticAt _).comp (anaDot (anaTangent ha hb) (B := fun _ => w) analyticAt_const)
  have hv := (ht u).add ((analyticAt_const (v := I)).mul (ht v))
  filter_upwards [h.left.eventually_analyticAt,h.right.eventually_analyticAt,
    eventually_eventually_nhds.mpr h.relation,hd.continuousAt.eventually_ne h.det,
    hv.continuousAt.eventually_ne h.visible] with x hm hl hr hd hv
  exact ⟨hm,hl,hr,hv,hd⟩

lemma of_graph (ha : AnalyticAt ℝ a p) (hb : AnalyticAt ℝ b p)
    (hf : AnalyticAt ℝ F (pair a b p)) (hg : c =ᶠ[𝓝 p] F ∘ pair a b)
    (hv : Symbol.offHorizontal a b p u v) (hd : Symbol.pF u v a b F p ≠ 0) :
    Chart a b c (Bivariate.step e₁ F ∘ pair a b) (Bivariate.step e₂ F ∘ pair a b) u v p := by
  have hp := Null.ana_pair ha hb
  refine ⟨(step_analytic hf _).comp hp,(step_analytic hf _).comp hp,?_,hv,hd⟩
  filter_upwards [ha.eventually_analyticAt,hb.eventually_analyticAt,
    hp.continuousAt.eventually hf.eventually_analyticAt,eventually_eventually_nhds.mpr hg]
    with x hx hy hF he
  rw [grad_congr (a := c) (b := F ∘ pair a b) he,grad_chain hx.differentiableAt hy.differentiableAt hF.differentiableAt]
  rfl

lemma Chart.pull (h : Chart a b c m l u v p) (ha : AnalyticAt ℝ a p) (hb : AnalyticAt ℝ b p)
    (hc : AnalyticAt ℝ c p) :
    grad (atPoint hc) = atPoint h.left • grad (atPoint ha) + atPoint h.right • grad (atPoint hb) := by
  rw [grad_at,grad_at,grad_at]
  funext i
  apply (eq_iff (anaCoord (anaGrad hc) i)
    ((h.left.mul (anaCoord (anaGrad ha) i)).add (h.right.mul (anaCoord (anaGrad hb) i)))).mpr
  exact h.relation.mono fun _ hx => congrFun hx i

lemma Chart.along_ne (h : Chart a b c m l u v p) (ha : AnalyticAt ℝ a p)
    (hb : AnalyticAt ℝ b p) :
    along u v (ev ∘ (grad (atPoint ha) ⨯₃ grad (atPoint hb))) ≠ 0 := by
  rw [grad_at,grad_at,cross_pack]
  have he : along u v (ev ∘ pack (anaTangent ha hb)) =
      ((tangent a b p ⬝ᵥ u:ℝ):ℂ) + I*((tangent a b p ⬝ᵥ v:ℝ):ℂ) := by
    simp only [along,ev,pack,Function.comp_apply,evaluate_at,leg,dotProduct_comm (axis _),dot_axis]
    simp only [Fin.sum_univ_three,dot₃]
    push_cast
    ring
  exact he.trans_ne h.visible

lemma Chart.symb (h : Chart a b c m l u v p) :
    transverse u v (atPoint h.left) (atPoint h.right) := by
  rw [transverse,ell_at,ell_at,square_at,square_at]
  exact h.det

end Heat.Helmholtz.Line
