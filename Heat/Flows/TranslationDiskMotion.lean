module

public import Heat.Flows.TranslationDiskDifferential
public import Heat.Flows.Angles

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

/-- Lift a planar rigid displacement to an axial Euclidean motion. -/
lemma motion (u v : ℂ) (hu : ‖u‖ = 1) :
    ∃ R : Motion, (∀ x, plane (R.act x) = u * plane x + v) ∧
      ∀ x, Heat.Weighted.Z (R.act x) = Heat.Weighted.Z x := by
  have he : u.re^2 + u.im^2 = 1 := by
    have ht := Complex.normSq_eq_norm_sq u
    rw [hu,Complex.normSq_apply] at ht
    linarith
  refine ⟨(Motion.shift ![v.re,v.im,0]).comp (Axis.spin u.re u.im he),?_,?_⟩
  · intro x
    rw [Motion.comp_act,Motion.shift_act,Axis.spin_act]
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,plane_re,plane_im]
    ring
  intro x
  rw [Motion.comp_act,Motion.shift_act,Axis.spin_act]
  simp [Heat.Weighted.Z]

lemma mem (R : Motion) (hx : x ∈ ball (R.rev.act p) ρ) : R.act x ∈ ball p ρ := by
  rw [← R.pull_ball] at hx
  exact hx

lemma rotate {u : ℂ} {R : Motion} (he : ∀ x, plane (R.act x) = u * plane x + 0)
    (hz : z ∈ disk (R.rev.act p) ρ) : u*z ∈ disk p ρ := by
  obtain ⟨x,hx,rfl⟩ := onto hz
  rw [← add_zero (u * plane x),← he x]
  exact projection (mem R hx)

end Disk
end TranslationODE
end Heat.Flows
