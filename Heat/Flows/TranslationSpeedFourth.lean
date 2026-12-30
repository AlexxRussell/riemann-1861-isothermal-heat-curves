module

public import Heat.Flows.TranslationSpeedDistance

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

theorem Axial.fourth_positive (H : Axial (ball p ρ) a b) (hδ : 0 < δ)
    (he : ball o δ ⊆ ball p ρ) (hc : Adapted (ball o δ) a (logarithm a))
    (hk : k ≠ 0) (ht : Fourth (ball o δ) a (logarithm a) k) :
    ∀ x ∈ ball p ρ, 0 < square a x := by
  obtain ⟨m,v,hv⟩ := distance_identity hc hδ hk ht
  have hh : EqOn (fun x => square a x * distanceSq m v x)
      (fun x => exp (k*horizontal a x)^2) (ball p ρ) :=
    extend_real (preconnected_ball _ _) (mem_ball hδ) hc.dom he
      (fun _ hx => (square_analytic (H.first _ hx)).mul (distance_analytic m v _))
      (fun _ hx => (analyticAt_const.mul (H.horizontal_analytic hx)).rexp.pow 2)
      (fun x hx => hv x hx)
  intro x hx
  have hz : square a x * distanceSq m v x = exp (k*horizontal a x)^2 := hh hx
  exact (H.nonneg hx).lt_of_ne (fun he => by
    rw [← he,zero_mul] at hz
    exact pow_ne_zero _ (exp_pos _).ne' hz.symm)

/-- Nonvanishing of the mixed product rules out critical points
of the new invariant coordinate in the fourth family. -/
theorem Axial.fourth_good (H : Axial (ball p ρ) a b) (hδ : 0 < δ)
    (he : ball o δ ⊆ ball p ρ) (hc : Adapted (ball o δ) a (logarithm a))
    (hk : k ≠ 0) (ht : Fourth (ball o δ) a (logarithm a) k) :
    Good (ball p ρ) a := by
  have hp := H.fourth_positive hδ he hc hk ht
  have ha : AnalyticOnNhd ℝ (logarithm a) (ball p ρ) :=
    fun _ hx => logarithm_analytic (H.first _ hx) (hp _ hx)
  have hh : EqOn (fun x => gradient a x ⬝ᵥ gradient (logarithm a) x)
      (fun x => k*square a x) (ball p ρ) := by
    refine extend_real (preconnected_ball _ _) (mem_ball hδ) hc.dom he
      (fun _ hx => anaDot (anaGrad (H.first _ hx)) (anaGrad (ha _ hx)))
      (fun _ hx => analyticAt_const.mul (square_analytic (H.first _ hx))) ?_
    intro x hx
    exact (ht.2.2 x hx).trans (congrArg (k * ·) (hc.square_eq hx).symm)
  intro x hx
  refine ⟨hp _ hx,fun hn => ?_⟩
  have heq : gradient a x ⬝ᵥ gradient (logarithm a) x = k*square a x := hh hx
  rw [hn,dotProduct_zero] at heq
  exact mul_ne_zero hk (hp _ hx).ne' heq.symm

end Spatial
end TranslationODE
end Heat.Flows
