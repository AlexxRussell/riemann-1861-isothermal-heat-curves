module

public import Heat.Flows.TranslationDiskLift
public import Heat.Flows.HelixDifferentiation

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

def radiusLog (k : ℝ) (a b : Scalar) : Scalar :=
  fun x => k * horizontal a x + (-1) * b x + 0

def angleWeight (k : ℝ) (a : Scalar) := Helix.weight k ∘ horizontal a

lemma radius_eq (k : ℝ) (a b : Scalar) (x : Point) :
    radiusLog k a b x = k*(a x-Heat.Weighted.Z x)-b x := by
  rw [radiusLog,horizontal_eq]
  ring

namespace Chart
variable (H : Adapted (ball p ρ) a b)
include H

lemma grad_log (k : ℝ) (hx : x ∈ ball p ρ) :
    gradient (radiusLog k a b) x = k • gradient (horizontal a) x - gradient b x := by
  unfold radiusLog
  rw [grad_affine (analytic H hx).differentiableAt (H.second _ hx).differentiableAt]
  simp [sub_eq_add_neg]

lemma grad_angle (k : ℝ) (hx : x ∈ ball p ρ) :
    gradient (angleWeight k a) x = (-k*angleWeight k a x) • gradient (horizontal a) x := by
  unfold angleWeight
  rw [grad_scalar (analytic H hx).differentiableAt
    (by unfold Helix.weight;fun_prop),Helix.weight_diff,Function.comp_apply]

lemma analytic_angle (k : ℝ) (hx : x ∈ ball p ρ) : AnalyticAt ℝ (angleWeight k a) x :=
  (show AnalyticAt ℝ (Helix.weight k) (horizontal a x) by
    apply ContDiffAt.analyticAt
    unfold Helix.weight
    fun_prop).comp (analytic H hx)

lemma harmonic_log (ht : Fourth (ball p ρ) a b k) : Harmonic p ρ (radiusLog k a b) := by
  constructor
  · exact fun _ hx => ((analyticAt_const.mul (analytic H hx)).add
      (analyticAt_const.mul (H.second _ hx))).add analyticAt_const
  · intro x hx
    simp [grad_log H k hx,fixed H hx,H.fixed x hx]
  intro x hx
  unfold radiusLog
  rw [lap_affine (analytic H hx).contDiffAt (H.second _ hx).contDiffAt,lap H hx,
    ht.1 _ hx,ht.2.1 _ hx]
  ring

lemma harmonic_angle (ht : Fourth (ball p ρ) a b k) : Harmonic p ρ (angleWeight k a) := by
  refine ⟨fun _ hx => analytic_angle H k hx,?_,?_⟩
  · intro x hx
    simp [grad_angle H k hx,fixed H hx]
  intro x hx
  unfold angleWeight
  rw [lap_scalar (analytic H hx).contDiffAt (by unfold Helix.weight;fun_prop),
    Helix.weight_second,Helix.weight_diff,lap H hx,ht.1 _ hx,norm H hx]
  ring

end Chart

end Disk
end TranslationODE
end Heat.Flows
