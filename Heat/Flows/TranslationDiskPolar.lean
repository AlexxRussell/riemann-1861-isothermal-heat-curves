module

public import Heat.Flows.TranslationDiskOrientation
public import Heat.Flows.LocalMotionDerivative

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

open Spatial
variable {a b : Scalar} {k d : ℝ}

/-- Both the position of the axis and the additive angle constant
are recovered from the affine exponential law. -/
lemma polar (H : Adapted (ball p ρ) a b) (hr : 0 < ρ) (hk : k ≠ 0)
    (ht : Fourth (ball p ρ) a b k) :
    ∃ (R : Motion) (l d : ℝ) (θ : Scalar), l ≠ 0 ∧
      Polar.Branch (ball (R.rev.act p) ρ) θ ∧
      (∀ x, Heat.Weighted.Z (R.act x) = Heat.Weighted.Z x) ∧
      (∀ x, θ x = l * angleWeight k a (R.act x)) ∧
      ∀ x ∈ ball (R.rev.act p) ρ, radiusLog k a b (R.act x) = d+log (Heat.Weighted.r x) := by
  obtain ⟨j,h,hp,hj,hh⟩ := lift_fourth H hr hk ht
  obtain ⟨m,v,l,c,hm,hl,he⟩ := hp.affine hk
  obtain ⟨R,hZ,hR⟩ := orientation m v c hm
  let θ : Scalar := fun x => l * angleWeight k a (R.act x)
  have hv (x) (hx : x ∈ ball (R.rev.act p) ρ) :
      0 < Heat.Weighted.r x ∧
      radiusLog k a b (R.act x) = log ‖m‖ + log (Heat.Weighted.r x) ∧
      Heat.Weighted.r x * cos (θ x) = x 0 ∧ Heat.Weighted.r x * sin (θ x) = x 1 := by
    have h₀ := mem R hx
    obtain ⟨h₁,h₂⟩ := he _ (projection h₀)
    have hv := polar_values (x := x) (z := h (plane (R.act x)) + -((c:ℂ)*Complex.I))
      (norm_pos_iff.mpr hm) (by rw [Complex.exp_add,h₁,hR])
    have hi : (h (plane (R.act x)) + -((c:ℂ)*Complex.I)).im = θ x := by
      rw [Complex.add_im,h₂,Complex.neg_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
        Complex.I_im,Complex.I_re]
      unfold θ
      rw [hj h₀,real_eq]
      ring
    have h₃ : (h (plane (R.act x)) + -((c:ℂ)*Complex.I)).re = radiusLog k a b (R.act x) := by
      simp [hh h₀,real_eq]
    rw [hi,h₃] at hv
    exact hv
  exact ⟨R,l,log ‖m‖,θ,hl,⟨open_ball _ _,fun _ hx => (hv _ hx).1,fun x hx =>
    analyticAt_const.mul ((Chart.analytic_angle H k (mem R hx)).comp (R.analytic x)),
    fun _ hx => (hv _ hx).2.2.1,fun _ hx => (hv _ hx).2.2.2⟩,
    hZ,fun _ => rfl,fun _ hx => (hv _ hx).2.1⟩

end Disk
end TranslationODE
end Heat.Flows
