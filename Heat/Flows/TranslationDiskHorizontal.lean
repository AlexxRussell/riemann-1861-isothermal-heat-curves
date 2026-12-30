module

public import Heat.Flows.TranslationDiskPair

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

def horizontal (a : Scalar) : Scalar := fun x => 1*a x + (-1)*Heat.Weighted.Z x + 0

lemma horizontal_eq (a : Scalar) (x : Point) :
    horizontal a x = a x - Heat.Weighted.Z x := by simp [horizontal,sub_eq_add_neg]

lemma proj_Z (x : Point) (v : Point) : gradient Heat.Weighted.Z x ⬝ᵥ v = v 2 := by
  simp [z_grad]
  rfl

namespace Chart
variable (H : Adapted (ball p ρ) a b)
include H

lemma analytic (hx : x ∈ ball p ρ) : AnalyticAt ℝ (horizontal a) x := by
  have hz : AnalyticAt ℝ Heat.Weighted.Z x := by
    apply ContDiffAt.analyticAt
    unfold Heat.Weighted.Z
    fun_prop
  exact ((analyticAt_const.mul (H.first _ hx)).add (analyticAt_const.mul hz)).add analyticAt_const

lemma grad (hx : x ∈ ball p ρ) :
    gradient (horizontal a) x = gradient a x - gradient Heat.Weighted.Z x := by
  unfold horizontal
  rw [grad_affine (H.first _ hx).differentiableAt
    ((smooth_Z x).differentiableAt (by decide))]
  simp [sub_eq_add_neg]

lemma fixed (hx : x ∈ ball p ρ) : gradient (horizontal a) x 2 = 0 := by
  simp [grad H hx,H.translation _ hx,z_grad]

lemma lap (hx : x ∈ ball p ρ) : laplacian (horizontal a) x = laplacian a x := by
  unfold horizontal
  rw [lap_affine (H.first _ hx).contDiffAt (smooth_Z _),lap_Z]
  ring

lemma norm (hx : x ∈ ball p ρ) :
    gradient (horizontal a) x ⬝ᵥ gradient (horizontal a) x = exp (b x)^2 := by
  rw [grad H hx,sub_dotProduct,dotProduct_sub,dotProduct_sub,H.scale _ hx,
    dotProduct_comm (gradient a x),proj_Z,proj_Z,H.translation _ hx,z_grad]
  simp only [cons_val]
  ring

lemma mixed (hx : x ∈ ball p ρ) :
    gradient (horizontal a) x ⬝ᵥ gradient b x = gradient a x ⬝ᵥ gradient b x := by
  rw [grad H hx,sub_dotProduct,proj_Z,H.fixed _ hx,sub_zero]

end Chart

end Disk
end TranslationODE
end Heat.Flows
