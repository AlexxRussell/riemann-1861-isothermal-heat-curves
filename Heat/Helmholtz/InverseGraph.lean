module

public import Heat.Helmholtz.InverseValid

@[expose] public section

/-! Lift an invertible analytic graph on a real Helmholtz triple to the intrinsic germ criteria. -/

noncomputable section
namespace Heat.Helmholtz.Invertible
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line hiding read

open ScalarJet (GA read lift solid cvanish)

open Conic Polynomial
open scoped Polynomial

open Bivariate (step step_analytic step_second)
variable {p : Point} {a b c : Scalar} {F : Labels → ℝ}
  {B : Set Point} {μ ν σ : ℝ} {G : Fin 3 → germs p}


def coeff (ha : AnalyticAt ℝ a p) (hb : AnalyticAt ℝ b p)
    (hf : AnalyticAt ℝ F (pair a b p)) := Null.atPoint (hf.comp (Null.ana_pair ha hb))

lemma grad_coeff (ha : AnalyticAt ℝ a p) (hb : AnalyticAt ℝ b p)
    (hf : AnalyticAt ℝ F (pair a b p)) :
    Line.grad (coeff ha hb hf) =
      coeff ha hb (step_analytic hf e₁) • Line.grad (Null.atPoint ha) +
      coeff ha hb (step_analytic hf e₂) • Line.grad (Null.atPoint hb) := by
  funext i
  apply Null.incl_inj
  rw [Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul]
  have he := Null.base_deriv ha hb hf (axis i)
  simp only [Null.base,Null.germ,Null.dir_incl] at he
  exact he

lemma mixed (ha : AnalyticAt ℝ a p) (hb : AnalyticAt ℝ b p)
    (hf : AnalyticAt ℝ F (pair a b p)) :
    coeff ha hb (step_analytic (step_analytic hf e₁) e₂) =
    coeff ha hb (step_analytic (step_analytic hf e₂) e₁) :=
  Null.incl_inj (Null.mixed_partials ha hb hf)

def Sheet.det (s : Sheet G) := evaluate p s.u * evaluate p s.r - (evaluate p s.v)^2

lemma det_eq (ha : AnalyticAt ℝ a p) (hb : AnalyticAt ℝ b p)
    (hf : AnalyticAt ℝ F (pair a b p)) :
    evaluate p (coeff ha hb (step_analytic (step_analytic hf e₁) e₁)) *
    evaluate p (coeff ha hb (step_analytic (step_analytic hf e₂) e₂)) -
    (evaluate p (coeff ha hb (step_analytic (step_analytic hf e₂) e₁)))^2 =
      Null.detH F (pair a b p) := by
  simp only [coeff,evaluate_at,Function.comp_apply,step_second _ _ hf,Null.detH]

def Ready (a b : Scalar) (F : Labels → ℝ) :=
  Qualified (Helmholtz.tangent a b) (step e₁ F ∘ pair a b) (step e₂ F ∘ pair a b)

theorem ready (a b : Scalar) (F : Labels → ℝ) :
    ∀ᶠ p in residual Point, Ready a b F p := qualified _ _ _

theorem valid_graph (ho : IsOpen B) (hx : p ∈ B) (ht : Triple B a b c μ ν σ)
    (hd : Symbol.deviation a b p ≠ 0) (hf : AnalyticAt ℝ F (pair a b p))
    (hg : c =ᶠ[𝓝 p] F ∘ pair a b) (hi : Null.detH F (pair a b p) ≠ 0)
    (h : Ready a b F p) :
    ∃ s : Sheet (input ho hx ht), Valid s ∧ s.det = Null.detH F (pair a b p) := by
  have ha := Reg.eigen_analytic ho ht.first _ hx
  have hb := Reg.eigen_analytic ho ht.second _ hx
  have hc := Reg.eigen_analytic ho ht.third _ hx
  have hp := Null.ana_pair ha hb
  have hr : Helmholtz.tangent a b p ≠ 0 := Symbol.deviation_ne_regular hd
  have ht' := anaTangent ha hb
  obtain ⟨u,_,k,_,hn,hv,he⟩ := Symbol.detect_invertible ha hb hf hi hd
  have hq := of_graph ha hb hf hg hv he
  let s : Sheet (input ho hx ht) := {
    m := coeff ha hb (step_analytic hf e₁)
    l := coeff ha hb (step_analytic hf e₂)
    u := coeff ha hb (step_analytic (step_analytic hf e₁) e₁)
    v := coeff ha hb (step_analytic (step_analytic hf e₂) e₁)
    r := coeff ha hb (step_analytic (step_analytic hf e₂) e₂)
    graph := hq.pull ha hb hc
    left := by rw [grad_coeff,mixed ha hb hf]; rfl
    right := grad_coeff ha hb _
    regular := by
      rw [axisC,tangent_at]
      change imb (Helmholtz.tangent a b p) ⬝ᵥ imb (Helmholtz.tangent a b p) ≠ 0
      rw [imb_dot]
      exact Complex.ofReal_ne_zero.mpr (dot_pos hr).ne'
    invert := by
      have hδ := (det_eq ha hb hf).trans_ne hi
      simpa only [ev,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_pow] using
        Complex.ofReal_ne_zero.mpr hδ
  }
  refine ⟨s,?_,det_eq ha hb hf⟩
  apply qualify s ((step_analytic hf e₁).comp hp) ((step_analytic hf e₂).comp hp)
    ht' rfl rfl (tangent_at ho hx ht) hr _ (isotropic_ray hn) _ _ h
  · intro w hw hz
    obtain ⟨u,v,hn,rfl⟩ := hw.ray
    rw [←show alongC (ray u v) 0 (Conic.tangent (input ho hx ht)) =
      axisC (input ho hx ht) ⬝ᵥ ray u v from rfl,tangent_at,along_zero] at hz
    rw [tangent_at]
    exact horizontal_ne ha hb hd hn hz
  · exact hq.along_ne ha hb
  rw [wr,first_ray,first_ray,second_ray,second_ray,mul_comm (Line.square _ _ _)]
  exact hq.symb

end Heat.Helmholtz.Invertible
