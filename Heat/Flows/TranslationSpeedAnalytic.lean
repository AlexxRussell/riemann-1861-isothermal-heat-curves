module

public import Heat.Flows.TranslationSpeedRaw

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

lemma square_analytic (ha : AnalyticAt ℝ a x) : AnalyticAt ℝ (square a) x :=
  (speed_analytic ha).sub analyticAt_const

lemma logarithm_analytic (ha : AnalyticAt ℝ a x) (hp : 0 < square a x) :
    AnalyticAt ℝ (logarithm a) x := by
  have hh := (square_analytic ha).contDiffAt (n := ω)
  exact ((hh.log hp.ne').div_const 2).analyticAt

lemma logarithm_sq (hp : 0 < square a x) : exp (logarithm a x)^2 = square a x := by
  rw [logarithm,pow_two,← Real.exp_add,add_halves,Real.exp_log hp]

lemma logarithm_grad (ha : AnalyticAt ℝ a x) (hp : 0 < square a x) :
    gradient (logarithm a) x = ((square a x)⁻¹/2) • gradient (square a) x := by
  let F := fun t : ℝ => log t / 2
  have hd : HasDerivAt F ((square a x)⁻¹/2) (square a x) :=
    (Real.hasDerivAt_log hp.ne').div_const _
  change gradient (F ∘ square a) x = _
  rw [grad_scalar (square_analytic ha).differentiableAt hd.differentiableAt,hd.deriv]

lemma logarithm_of_exp (he : square a x = exp (f x)^2) : logarithm a x = f x := by
  rw [logarithm,he,pow_two,← Real.exp_add,Real.log_exp]
  ring

lemma logarithm_ne (ha : AnalyticAt ℝ a x) (hp : 0 < square a x)
    (hn : gradient (square a) x ≠ 0) : gradient (logarithm a) x ≠ 0 := by
  rw [logarithm_grad ha hp]
  exact smul_ne_zero (by positivity) hn

namespace Axial
variable (H : Axial B a b)
include H

lemma horizontal_analytic (hx : x ∈ B) : AnalyticAt ℝ (Disk.horizontal a) x := by
  have hz : AnalyticAt ℝ Heat.Weighted.Z x := by
    apply ContDiffAt.analyticAt
    unfold Heat.Weighted.Z
    fun_prop
  exact ((analyticAt_const.mul (H.first _ hx)).add (analyticAt_const.mul hz)).add analyticAt_const

lemma horizontal_fixed (hx : x ∈ B) : gradient (Disk.horizontal a) x 2 = 0 := by
  unfold Disk.horizontal
  rw [grad_affine (H.first _ hx).differentiableAt ((smooth_Z x).differentiableAt (by decide))]
  simp [H.translation _ hx,z_grad]

lemma horizontal_lap (hx : x ∈ B) : laplacian (Disk.horizontal a) x = laplacian a x := by
  unfold Disk.horizontal
  rw [lap_affine (H.first _ hx).contDiffAt (smooth_Z _),lap_Z]
  ring

end Axial

end Spatial
end TranslationODE
end Heat.Flows
