module

public import Heat.Flows.TranslationSpeedThird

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
variable {p o : Point} {ρ δ : ℝ} {a : Scalar} {k d : ℝ}

open Disk Transnormal.Translation.Conformal

lemma third_good_of_axial (ha : AnalyticOnNhd ℝ a (ball p ρ))
    (hv : ∀ x ∈ ball p ρ, gradient a x 2 = 1)
    (hδ : 0 < δ) (he : ball o δ ⊆ ball p ρ)
    (hc : Adapted (ball o δ) a (logarithm a))
    (hk : k ≠ 0) (ht : Third (ball o δ) a (logarithm a) k d) :
    Good (ball p ρ) a := by
  have hhor_ana : ∀ x ∈ ball p ρ, AnalyticAt ℝ (horizontal a) x := fun x hx => by
    have hz : AnalyticAt ℝ Heat.Weighted.Z x := by
      apply ContDiffAt.analyticAt
      unfold Heat.Weighted.Z
      fun_prop
    exact ((analyticAt_const.mul (ha _ hx)).add (analyticAt_const.mul hz)).add analyticAt_const
  have hhor_fix : ∀ x ∈ ball p ρ, gradient (horizontal a) x 2 = 0 := fun x hx => by
    unfold horizontal
    rw [grad_affine (ha _ hx).differentiableAt ((smooth_Z x).differentiableAt (by decide))]
    simp [hv _ hx,z_grad]
  have hhor_lap : ∀ x ∈ ball p ρ, laplacian (horizontal a) x = laplacian a x := fun x hx => by
    unfold horizontal
    rw [lap_affine (ha _ hx).contDiffAt (smooth_Z _),lap_Z]
    ring
  have hnorm : ∀ x ∈ ball p ρ,
      gradient (horizontal a) x ⬝ᵥ gradient (horizontal a) x = square a x := fun x hx => by
    unfold horizontal square speed
    rw [grad_affine (ha _ hx).differentiableAt ((smooth_Z x).differentiableAt (by decide)),
      one_smul,neg_one_smul,← sub_eq_add_neg,sub_dotProduct,dotProduct_sub,dotProduct_sub,
      dotProduct_comm (gradient a x) (gradient Heat.Weighted.Z x),proj_Z,proj_Z,hv _ hx,z_grad]
    simp only [cons_val]
    ring
  have hnonneg : ∀ x ∈ ball p ρ, 0 ≤ square a x := fun x hx => by
    rw [← hnorm x hx]
    by_cases hz : gradient (horizontal a) x = 0
    · simp [hz]
    exact (dot_pos hz).le
  have hh0 : EqOn (laplacian a) (fun _ => 0) (ball p ρ) :=
    extend_real (preconnected_ball _ _) (mem_ball hδ) (open_ball _ _) he
      (fun _ hx => Fiber.anaLap (ha _ hx)) (fun _ _ => analyticAt_const)
      (fun x hx => ht.1 x hx)
  have hharm : Harmonic p ρ (horizontal a) :=
    ⟨hhor_ana,hhor_fix,fun x hx => (hhor_lap x hx).trans (hh0 hx)⟩
  obtain ⟨j,hj,h₀⟩ := hharm.complex (he (mem_ball hδ)).1
  obtain ⟨h,hp,h₁⟩ := lift_third_with hc hδ ht (hj.mono (subset_disk he)) (h₀.mono he)
  obtain ⟨C,hC,h₂⟩ := hp.symbol_law hk
  let q := potential C k d j
  have hq : AnalyticOnNhd ℝ q (ball p ρ) :=
    fun _ hx => potential_analytic _ _ _ (hj _ (projection hx))
  have hval : EqOn (square a) (fun x => exp (q x)^2) (ball p ρ) := by
    refine extend_real (preconnected_ball _ _) (mem_ball hδ) hc.dom he
      (fun _ hx => square_analytic (ha _ hx)) (fun _ hx => (hq _ hx).rexp.pow 2) ?_
    intro x hx
    change square a x = exp (potential C k d j x)^2
    rw [hc.square_eq hx,h₁ hx,real_eq,potential,Transnormal.Translation.Conformal.label,real_eq,
      Function.comp_apply,h₂ _ (projection hx),add_sub_cancel_right]
  have hw : EqOn (logarithm a) q (ball p ρ) :=
    fun x hx => logarithm_of_exp (f := q) (hval hx)
  intro x hx
  have hn : 0 < square a x := by
    rw [hval hx]
    positivity
  have hr : deriv j (plane x) ≠ 0 := by
    intro hz
    rw [← hnorm x hx,lift_norm hj h₀ hx,hz,norm_zero] at hn
    norm_num at hn
  refine ⟨hn,?_⟩
  rw [grad_congr (hw.eventuallyEq_of_mem ((open_ball p ρ).mem_nhds hx))]
  exact potential_regular d hC hk (hj _ (projection hx)) hr

end Spatial
end TranslationODE
end Heat.Flows
