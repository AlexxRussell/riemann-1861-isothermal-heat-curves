module

public import Heat.Flows.EqualBasic

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace EqualMetric
open Snapshot Heat.Helmholtz Heat.Helmholtz.Fiber Quadratic Thermal FiniteHeat

variable {B : Set Point} {I : Set ℝ} {a b f g F G : Scalar} {x y d w : Point}


def shape (f F G : Scalar) : Scalar := fun x =>
  D (gradient F x) (gradient f) x ⬝ᵥ gradient G x

lemma gamma_shape (hf : AnalyticAt ℝ f x) (_hF : AnalyticAt ℝ F x) (hG : AnalyticAt ℝ G x) :
    gamma F (gamma f G) x = shape f F G x + shape G F f x := by
  have ha : AnalyticAt ℝ (gamma f G) x := anaDot (anaGrad hf) (anaGrad hG)
  change gradient F x ⬝ᵥ gradient (gamma f G) x = _
  rw [dotProduct_comm,← D_grad _ ha]
  unfold gamma shape
  rw [D_dot _ (anaGrad hf) (anaGrad hG),dotProduct_comm (gradient f x)]

lemma recover (hf : AnalyticAt ℝ f x) (hF : AnalyticAt ℝ F x) (hG : AnalyticAt ℝ G x) :
    2 * shape f F G x =
      gamma F (gamma f G) x + gamma G (gamma f F) x - gamma f (gamma F G) x := by
  rw [gamma_shape hf hF hG,gamma_shape hf hG hF,gamma_shape hF hf hG]
  unfold shape
  rw [D_grad_symm (gradient G x) (gradient F x) hf,D_grad_symm (gradient F x) (gradient f x) hG,
    D_grad_symm (gradient G x) (gradient f x) hF]
  ring

theorem horizontal (h : Data B a b) (hf : spatial B (fibres a b) f)
    (hF : spatial B (fibres a b) F) (hG : spatial B (fibres a b) G) :
    descends B (fibres a b) (shape f F G) := by
  intro x hx y hy he
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  rw [recover (hf.1 _ hx) (hF.1 _ hx) (hG.1 _ hx),recover (hf.1 _ hy) (hF.1 _ hy) (hG.1 _ hy),
    (closed h hF (closed h hf hG)).2 _ hx _ hy he,
    (closed h hG (closed h hf hF)).2 _ hx _ hy he,
    (closed h hf (closed h hF hG)).2 _ hx _ hy he]

end EqualMetric
end Heat.Flows
