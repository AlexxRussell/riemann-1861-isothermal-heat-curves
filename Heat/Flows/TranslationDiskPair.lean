module

public import Heat.Flows.TranslationDiskPrimitive
public import Heat.Flows.TranslationDiskConstant

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace TranslationODE
open Heat.Helmholtz Transnormal.Translation Transnormal.Translation.Conformal
open Quadratic Bivariate Heat.Weighted
open scoped ContDiff
namespace Disk

variable {p x : Point} {q : Labels} {ρ : ℝ} {z : ℂ} {f g : Scalar} {j h : ℂ → ℂ}

/-- Two harmonic functions lifted to holomorphic functions on the
horizontal disk. The first lift has nonvanishing derivative. -/
structure Pair (p : Point) (ρ : ℝ) (j h : ℂ → ℂ) : Prop where
  radius : 0 < ρ
  left : AnalyticOnNhd ℂ j (disk p ρ)
  right : AnalyticOnNhd ℂ h (disk p ρ)
  regular : ∀ z ∈ disk p ρ, deriv j z ≠ 0

namespace Pair
variable (H : Pair p ρ j h)
include H

lemma at_center : plane p ∈ disk p ρ := Metric.mem_ball_self H.radius

lemma mixed (hx : x ∈ ball p ρ) :
    gradient (realOf j) x ⬝ᵥ gradient (realOf h) x =
      (deriv h (plane x)/deriv j (plane x)).re * ‖deriv j (plane x)‖^2 :=
  real_weight (H.left _ (projection hx)) (H.right _ (projection hx))
    (div_mul_cancel₀ _ (H.regular _ (projection hx))).symm

lemma ratio {k d : ℝ}
    (hr : ∀ z ∈ disk p ρ, (deriv h z / deriv j z).re = k*(h z).re + d) :
    ∃ C : ℂ, C.re = d ∧ ∀ z ∈ disk p ρ, deriv h z = ((k:ℂ)*h z+C)*deriv j z := by
  let F (z : ℂ) := deriv h z / deriv j z - (k:ℂ)*h z
  have hd (z) (hz : z ∈ disk p ρ) : DifferentiableAt ℂ F z :=
    (((H.right _ hz).deriv.differentiableAt).div
      (H.left _ hz).deriv.differentiableAt (H.regular z hz)).sub
        ((H.right _ hz).differentiableAt.const_mul _)
  have he (z) (hz : z ∈ disk p ρ) : (F z).re = d := by
    simp only [F,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,hr z hz]
    ring
  obtain ⟨C,hC⟩ := real_constant H.radius hd he
  refine ⟨C,by rw [← hC _ H.at_center]; exact he _ H.at_center,fun z hz => ?_⟩
  rw [← hC _ hz]
  unfold F
  rw [add_sub_cancel,div_mul_cancel₀ _ (H.regular _ hz)]

end Pair

end Disk
end TranslationODE
end Heat.Flows
