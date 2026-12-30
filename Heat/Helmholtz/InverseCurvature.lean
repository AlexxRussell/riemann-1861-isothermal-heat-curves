module

public import Heat.Helmholtz.InverseOpen
public import Heat.Helmholtz.SheetGram

@[expose] public section

/-! A denominator-free test for nonzero Hessian determinant on a triple of analytic functions. -/

noncomputable section
namespace Heat.Helmholtz.Invertible
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line hiding read step

open ScalarJet (GA read lift solid cvanish)

open Conic Polynomial
open scoped Polynomial

open Bivariate (step step_analytic step_second)
variable {p : Point} {a b c : Scalar} {F : Labels → ℝ}
  {B : Set Point} {μ ν σ : ℝ} {G : Fin 3 → germs p}


def moment (a b d e : Scalar) (x : Point) :=
  Helmholtz.tangent d e x ⬝ᵥ Helmholtz.tangent a b x

def quotient (M N : Scalar) (x : Point) :=
  N x • gradient M x - M x • gradient N x

def curvature (a b c : Scalar) (x : Point) :=
  quotient (moment a b c b) (moment a b a b) x ⨯₃
  quotient (moment a b a c) (moment a b a b) x

lemma ana_curvature (ha : AnalyticAt ℝ a p) (hb : AnalyticAt ℝ b p)
    (hc : AnalyticAt ℝ c p) : AnalyticAt ℝ (curvature a b c) p := by
  have t := anaTangent ha hb
  have n : AnalyticAt ℝ (moment a b a b) p := anaDot t t
  have m : AnalyticAt ℝ (moment a b c b) p := anaDot (anaTangent hc hb) t
  have l : AnalyticAt ℝ (moment a b a c) p := anaDot (anaTangent ha hc) t
  exact anaCross (anaSub (anaSmul n (anaGrad m)) (anaSmul m (anaGrad n)))
    (anaSub (anaSmul n (anaGrad l)) (anaSmul l (anaGrad n)))

lemma quotient_eq {M N f : Scalar} (hn : AnalyticAt ℝ N p)
    (hf : AnalyticAt ℝ f p) (he : M =ᶠ[𝓝 p] (fun x => f x * N x)) :
    quotient M N p = (N p)^2 • gradient f p := by
  rw [quotient,grad_congr he,Hol.product_gradient hf.differentiableAt hn.differentiableAt,
    he.self_of_nhds,smul_add,smul_smul,smul_smul,pow_two,mul_comm (N p) (f p),
    add_sub_cancel_right]

lemma moment_eq (ha : AnalyticAt ℝ a p) (hb : AnalyticAt ℝ b p)
    (hf : AnalyticAt ℝ F (pair a b p)) (hg : c =ᶠ[𝓝 p] F ∘ pair a b) :
    moment a b c b p = step e₁ F (pair a b p) * moment a b a b p ∧
    moment a b a c p = step e₂ F (pair a b p) * moment a b a b p := by
  simp only [moment,Helmholtz.tangent,grad_congr hg,grad_chain ha.differentiableAt
    hb.differentiableAt hf.differentiableAt,map_add,map_smul,LinearMap.add_apply,
    LinearMap.smul_apply,cross_self,smul_zero,add_zero,zero_add,smul_dotProduct,smul_eq_mul,
    step,and_self]

lemma area_factor (A B : Point) (u v r : ℝ) :
    (u • A + v • B) ⨯₃ (v • A + r • B) = (u*r-v^2) • (A ⨯₃ B) := by
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    cross_self,smul_zero,zero_add,add_zero,←cross_anticomm A B,smul_neg,smul_smul,
    pow_two]
  rw [sub_smul,sub_eq_add_neg,add_comm,mul_comm r u]

lemma gradient_step (ha : AnalyticAt ℝ a p) (hb : AnalyticAt ℝ b p)
    (hf : AnalyticAt ℝ F (pair a b p)) (v : Labels) :
    gradient (step v F ∘ pair a b) p =
      Hess F (pair a b p) e₁ v • gradient a p +
      Hess F (pair a b p) e₂ v • gradient b p := by
  rw [grad_chain ha.differentiableAt hb.differentiableAt (step_analytic hf v).differentiableAt]
  exact congrArg₂ (· + ·) (congrArg (· • gradient a p) (step_second e₁ v hf))
    (congrArg (· • gradient b p) (step_second e₂ v hf))

lemma curvature_eq (ha : AnalyticAt ℝ a p) (hb : AnalyticAt ℝ b p)
    (hf : AnalyticAt ℝ F (pair a b p)) (hg : c =ᶠ[𝓝 p] F ∘ pair a b) :
    curvature a b c p = ((moment a b a b p)^4 * Null.detH F (pair a b p)) •
      Helmholtz.tangent a b p := by
  have hq := Null.ana_pair ha hb
  have h := ha.eventually_analyticAt.and
    (hb.eventually_analyticAt.and ((hq.continuousAt.eventually hf.eventually_analyticAt).and
      (eventually_eventually_nhds.mpr hg)))
  have he := h.mono fun _ h => moment_eq h.1 h.2.1 h.2.2.1 h.2.2.2
  have ht := anaTangent ha hb
  have hn : AnalyticAt ℝ (moment a b a b) p := anaDot ht ht
  have hm : Hess F (pair a b p) e₂ e₁ = Hess F (pair a b p) e₁ e₂ :=
    (hf.contDiffAt (n := 2) |>.isSymmSndFDerivAt (by simp)).eq e₂ e₁
  rw [curvature,quotient_eq hn ((step_analytic hf e₁).comp hq) (he.mono (fun _ h => h.1)),
    quotient_eq hn ((step_analytic hf e₂).comp hq) (he.mono (fun _ h => h.2)),
    gradient_step ha hb hf,gradient_step ha hb hf,hm]
  simp only [map_smul,LinearMap.smul_apply,area_factor,smul_smul]
  rw [←mul_assoc,←pow_add]
  rfl

end Heat.Helmholtz.Invertible
