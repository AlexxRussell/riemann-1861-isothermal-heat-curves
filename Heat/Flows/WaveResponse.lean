module

public import Heat.Flows.WaveImages

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Frequencies
open Snapshot Heat.Helmholtz FiniteHeat Fixed EqualMetric Polynomial

variable {B : Set Point} {I : Set ℝ} {a b f : Scalar} {x y d w : Point}
    {E : Point → Point → Prop} {ho : IsOpen B} {μ : ℝ}

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {L : Submodule ℤ V} {ι : Type*} [Fintype ι]

namespace Images
variable (S : Images B E ι L) (k : dual L)
open Heat.Weighted

lemma response (F : ℝ → ℝ) (hF : Differentiable ℝ F) (x d : Point) :
    gradient (S.average k F) x ⬝ᵥ d =
      ∑ j, deriv F (k.val (S.position x j)) * k.val (S.velocity d j) := by
  have hh := grad_sum (f := fun j => F ∘ S.angle k j)
    (fun j => hF.comp ((plane_smooth _ _).differentiable (by decide))) (fun _ => 1) x
  simp only [one_mul,one_smul,Function.comp_apply] at hh
  unfold average
  rw [hh,sum_dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [grad_scalar (f := S.angle k j) (plane_analytic _ _ _).differentiableAt (hF _),
    angle_eq,smul_dotProduct,smul_eq_mul,angle,plane_grad,waveVector_dot]
  rfl

lemma response_sin (x d : Point) :
    gradient (S.average k sin) x ⬝ᵥ d =
      (amplitude (S.position x) (S.velocity d) k).re := by
  rw [S.response _ _ differentiable_sin,amplitude,Complex.re_sum]
  exact Finset.sum_congr rfl fun j _ => by
    simp [Real.deriv_sin,phase,Complex.mul_re,Complex.exp_ofReal_mul_I_re]
    ring

lemma response_cos (x d : Point) :
    gradient (S.average k cos) x ⬝ᵥ d =
      -(amplitude (S.position x) (S.velocity d) k).im := by
  rw [S.response _ _ differentiable_cos,amplitude,Complex.im_sum,←Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by
    simp [Real.deriv_cos,phase,Complex.mul_im,Complex.exp_ofReal_mul_I_im]
    ring

theorem visible_of_amplitude (i : ι)
    (h : amplitude (S.position x) (S.velocity d) k ≠ 0) :
    visible B E x d (S.energy k i) := by
  by_cases hr : (amplitude (S.position x) (S.velocity d) k).re = 0
  · refine ⟨_,(S.eigen_average k cosine_mode i).onSet B,S.basic k cos_add_int_mul_two_pi,?_⟩
    rw [response_cos,ne_eq,neg_eq_zero]
    exact fun hi => h (Complex.ext hr hi)
  refine ⟨_,(S.eigen_average k sine_mode i).onSet B,S.basic k sin_add_int_mul_two_pi,?_⟩
  rw [response_sin]
  exact hr

end Images
end Frequencies
end Heat.Flows
