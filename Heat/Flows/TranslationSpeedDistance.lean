module

public import Heat.Flows.TranslationSpeedExtend

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace TranslationODE
open Heat.Helmholtz hiding speed
open Heat.Weighted
open Quadratic FiniteHeat
open Moving.Spatial (speed speed_analytic)
open scoped ContDiff

namespace Spatial
variable {B U : Set Point} {p x y o : Point} {ρ δ : ℝ} {a b f g : Scalar}
  {I : Set ℝ} {u : ℝ → Scalar} {k d : ℝ}

open Disk Transnormal.Translation.Conformal
variable {j : ℂ → ℂ} {C : ℂ}

/-- A polynomial in horizontal coordinates, defined even on the
prospective axis of the fourth family. -/
def distanceSq (m v : ℂ) (x : Point) :=
  (m.re*x 0-m.im*x 1+v.re)^2 + (m.re*x 1+m.im*x 0+v.im)^2

lemma distance_analytic (m v : ℂ) (x : Point) : AnalyticAt ℝ (distanceSq m v) x := by
  apply ContDiffAt.analyticAt
  unfold distanceSq
  fun_prop

lemma distance_norm (m v : ℂ) (x : Point) : distanceSq m v x = ‖m*plane x+v‖^2 := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,plane_re,plane_im]
  simp only [distanceSq,pow_two]

lemma distance_identity (hc : Adapted (ball o δ) a (logarithm a)) (hδ : 0 < δ)
    (hk : k ≠ 0) (ht : Fourth (ball o δ) a (logarithm a) k) :
    ∃ m v : ℂ, ∀ x ∈ ball o δ, square a x * distanceSq m v x = exp (k*horizontal a x)^2 := by
  obtain ⟨j,h,hp,_,hh⟩ := lift_fourth hc hδ hk ht
  obtain ⟨m,v,_,_,_,_,hv⟩ := hp.affine hk
  refine ⟨m,v,fun x hx => ?_⟩
  have he : (h (plane x)).re = k*horizontal a x - logarithm a x := by
    rw [← real_eq,← hh hx,radiusLog]
    ring
  rw [distance_norm,← (hv _ (projection hx)).1,Complex.norm_exp,he,hc.square_eq hx,
    ← mul_pow,← Real.exp_add,add_sub_cancel]

end Spatial
end TranslationODE
end Heat.Flows
