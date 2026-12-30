module

public import Heat.Flows.TranslationDiskMotion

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

/-- The differential equation integrates on the entire projected disk.
The entire primitive has a single-valued inverse there. -/
lemma inverse {l k : ℝ} {D : ℂ} (hr : 0 < ρ) (hl : 0 < l)
    (hk : k ≠ 0) (hD : D ≠ 0) (ha : AnalyticOnNhd ℂ j (disk p ρ))
    (he : ∀ z ∈ disk p ρ, deriv j z = (l:ℂ) * Complex.exp (symbol D k (j z))) :
    ∃ F, Inverse (ball p ρ) l k D F j := by
  obtain ⟨F,hf,hg⟩ := primitives l k D (j (plane p)) (plane p)
  have ht (z) (hz : z ∈ disk p ρ) : HasDerivAt (fun w => F (j w) - w) 0 z := by
    refine (((hg _).comp z (ha _ hz).differentiableAt.hasDerivAt).sub
      (hasDerivAt_id' z)).congr_deriv ?_
    rw [he z hz,primitiveSlope,Complex.exp_neg]
    have hl' := Complex.ofReal_ne_zero.mpr hl.ne'
    field_simp
    ring
  obtain ⟨c,hc⟩ := uniform ht
  have hm := hc (plane p) (Metric.mem_ball_self hr)
  rw [hf,sub_self] at hm
  refine ⟨F,open_ball _ _,hl,hk,hD,hg,fun _ hx => ha _ (projection hx),?_⟩
  intro x hx
  filter_upwards [Metric.isOpen_ball.eventually_mem (projection hx)] with w hw
  exact sub_eq_zero.mp ((hc _ hw).trans hm.symm)

end Disk
end TranslationODE
end Heat.Flows
