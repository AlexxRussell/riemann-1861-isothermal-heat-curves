module

public import Heat.Flows.TranslationSpeedPotential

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

/-- The harmonic lift on the full disk can be used in the local
ODE. Its real exponential identity then continues across every
possible critical point of the original horizontal speed. -/
theorem Axial.third_good (H : Axial (ball p ρ) a b) (hδ : 0 < δ)
    (he : ball o δ ⊆ ball p ρ) (hc : Adapted (ball o δ) a (logarithm a))
    (hk : k ≠ 0) (ht : Third (ball o δ) a (logarithm a) k d) :
    Good (ball p ρ) a := by
  obtain ⟨j,hj,h₀⟩ := (H.harmonic hδ he ht).complex (he (mem_ball hδ)).1
  obtain ⟨h,hp,h₁⟩ := lift_third_with hc hδ ht (hj.mono (subset_disk he)) (h₀.mono he)
  obtain ⟨C,hC,h₂⟩ := hp.symbol_law hk
  let q := potential C k d j
  have hq : AnalyticOnNhd ℝ q (ball p ρ) :=
    fun _ hx => potential_analytic _ _ _ (hj _ (projection hx))
  have hv : EqOn (square a) (fun x => exp (q x)^2) (ball p ρ) := by
    refine extend_real (preconnected_ball _ _) (mem_ball hδ) hc.dom he
      (fun _ hx => square_analytic (H.first _ hx)) (fun _ hx => (hq _ hx).rexp.pow 2) ?_
    intro x hx
    change square a x = exp (potential C k d j x)^2
    rw [hc.square_eq hx,h₁ hx,real_eq,potential,Transnormal.Translation.Conformal.label,real_eq,
      Function.comp_apply,h₂ _ (projection hx),add_sub_cancel_right]
  have hw : EqOn (logarithm a) q (ball p ρ) :=
    fun x hx => logarithm_of_exp (f := q) (hv hx)
  intro x hx
  have hn : 0 < square a x := by
    rw [hv hx]
    positivity
  have hr : deriv j (plane x) ≠ 0 := by
    intro hz
    rw [← H.norm hx,lift_norm hj h₀ hx,hz,norm_zero] at hn
    norm_num at hn
  refine ⟨hn,?_⟩
  rw [grad_congr (hw.eventuallyEq_of_mem (H.dom.mem_nhds hx))]
  exact potential_regular d hC hk (hj _ (projection hx)) hr

end Spatial
end TranslationODE
end Heat.Flows
