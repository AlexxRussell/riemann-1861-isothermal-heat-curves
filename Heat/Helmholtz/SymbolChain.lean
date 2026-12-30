module

public import Heat.Helmholtz.SymbolGeometry

@[expose] public section

/-! The imaginary determinant at a real horizontal direction and an imaginary tangent. -/

noncomputable section
namespace Heat.Helmholtz.Symbol
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Bivariate (step step_analytic step_second)


open Complex

variable {x : Point} {a b f g : Scalar} {F : Labels → ℝ} {u v : Point}

lemma d_pair (ha : AnalyticAt ℝ a x) (hb : AnalyticAt ℝ b x)
    (hf : AnalyticAt ℝ F (pair a b x)) (u : Point) :
    D u (F ∘ pair a b) x =
    step e₁ F (pair a b x)*D u a x + step e₂ F (pair a b x)*D u b x := by
  rw [D_grad _ (hf.comp (Null.ana_pair ha hb)),grad_chain ha.differentiableAt hb.differentiableAt
    hf.differentiableAt,D_grad _ ha,D_grad _ hb,add_dotProduct,smul_dotProduct,smul_dotProduct]
  rfl

lemma tangent_pair (ha : AnalyticAt ℝ a x) (hb : AnalyticAt ℝ b x)
    (hf : AnalyticAt ℝ F (pair a b x)) (hv : D v a x = 0) (hw : D v b x = 0) :
    D v (F ∘ pair a b) x = 0 := by
  rw [d_pair ha hb hf,hv,hw,mul_zero,mul_zero,add_zero]

lemma tangent_mixed (ha : AnalyticAt ℝ a x) (hb : AnalyticAt ℝ b x)
    (hf : AnalyticAt ℝ F (pair a b x)) (hv : D v a x = 0) (hw : D v b x = 0) (u : Point) :
    D v (D u (F ∘ pair a b)) x =
      step e₁ F (pair a b x)*D v (D u a) x + step e₂ F (pair a b x)*D v (D u b) x := by
  have he : D u (F ∘ pair a b) =ᶠ[𝓝 x] fun y =>
      (step e₁ F ∘ pair a b) y * D u a y + (step e₂ F ∘ pair a b) y * D u b y := by
    filter_upwards [ha.eventually_analyticAt,hb.eventually_analyticAt,
      (Null.ana_pair ha hb).continuousAt.eventually hf.eventually_analyticAt] with y ha hb hf
    exact d_pair ha hb hf u
  have hf₁ := step_analytic hf e₁
  have hf₂ := step_analytic hf e₂
  have h₁ := hf₁.comp (Null.ana_pair ha hb)
  have h₂ := hf₂.comp (Null.ana_pair ha hb)
  rw [D_congr v he,D_add _ (anaMul h₁ (anaD ha u)) (anaMul h₂ (anaD hb u)),
    D_mul _ h₁ (anaD ha u),D_mul _ h₂ (anaD hb u),tangent_pair ha hb hf₁ hv hw,
    tangent_pair ha hb hf₂ hv hw,zero_mul,zero_mul,zero_add,zero_add]
  rfl

def determinant (u v : Point) (f g : Scalar) (x : Point) :=
  line u v f x * square u v g x - line u v g x * square u v f x

def pF (u v : Point) (a b : Scalar) (F : Labels → ℝ) (x : Point) :=
  determinant u v (step e₁ F ∘ pair a b) (step e₂ F ∘ pair a b) x

lemma det_im (hf : D v f x = 0) (hg : D v g x = 0) :
    (determinant u v f g x).im =
      2*(D u f x * D v (D u g) x - D u g x * D v (D u f) x) := by
  simp [determinant,line,square,hf,hg]
  ring

lemma pF_im (ha : AnalyticAt ℝ a x) (hb : AnalyticAt ℝ b x)
    (hf : AnalyticAt ℝ F (pair a b x)) (hv : D v a x = 0) (hw : D v b x = 0) (u : Point) :
    (pF u v a b F x).im =
      2*Null.detH F (pair a b x)*(D u a x * D v (D u b) x - D u b x * D v (D u a) x) := by
  have hf₁ := step_analytic hf e₁
  have hf₂ := step_analytic hf e₂
  have hm : Hess F (pair a b x) e₂ e₁ = Hess F (pair a b x) e₁ e₂ :=
    (hf.contDiffAt (n := 2) |>.isSymmSndFDerivAt (by simp)).eq e₂ e₁
  rw [pF,det_im (tangent_pair ha hb hf₁ hv hw) (tangent_pair ha hb hf₂ hv hw),
    tangent_mixed ha hb hf₁ hv hw,tangent_mixed ha hb hf₂ hv hw,d_pair ha hb hf₁,d_pair ha hb hf₂]
  simp only [Null.detH,step_second _ _ hf,hm]
  ring

end Heat.Helmholtz.Symbol
