module

public import Heat.Flows.TranslationDiskLift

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

lemma lift_third_with (H : Adapted (ball p ρ) a b) (hr : 0 < ρ)
    (ht : Third (ball p ρ) a b k d) (hj : AnalyticOnNhd ℂ j (disk p ρ))
    (he : EqOn (horizontal a) (realOf j) (ball p ρ)) :
    ∃ h, ThirdLifts p ρ k d j h ∧ EqOn b (realOf h) (ball p ρ) := by
  have h₂ : Harmonic p ρ b := ⟨H.second,H.fixed,ht.2.1⟩
  obtain ⟨h,hh,hf⟩ := h₂.complex hr
  have hs (x) (hx : x ∈ ball p ρ) : ‖deriv j (plane x)‖ = exp (b x) := by
    apply (sq_eq_sq₀ (norm_nonneg _) (exp_pos _).le).mp
    rw [← lift_norm hj he hx,Chart.norm H hx]
  have hp : Pair p ρ j h := by
    refine ⟨hr,hj,hh,?_⟩
    intro z hz
    obtain ⟨x,hx,rfl⟩ := onto hz
    exact norm_pos_iff.mp ((hs _ hx).symm ▸ exp_pos (b x))
  refine ⟨h,⟨hp,?_,?_,?_⟩,hf⟩
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := onto hz
    rw [hs _ hx,hf hx,real_eq]
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := onto hz
    have hm := lift_mixed hp he hf hx
    rw [Chart.mixed H hx,ht.2.2 _ hx,hs _ hx] at hm
    apply mul_right_cancel₀ (pow_ne_zero 2 (exp_pos (b x)).ne')
    rw [← hm,mul_comm _ (k*_+d),hf hx,real_eq]
  apply lift_nonzero hh hf (mem_ball hr)
  intro hg
  apply H.regular p (mem_ball hr)
  rw [hg,map_zero]

lemma lift_third (H : Adapted (ball p ρ) a b) (hr : 0 < ρ)
    (ht : Third (ball p ρ) a b k d) :
    ∃ j h, ThirdLifts p ρ k d j h ∧ EqOn (horizontal a) (realOf j) (ball p ρ) ∧
      EqOn b (realOf h) (ball p ρ) := by
  have h₁ : Harmonic p ρ (horizontal a) :=
    ⟨fun _ hx => Chart.analytic H hx,fun _ hx => Chart.fixed H hx,fun _ hx =>
      (Chart.lap H hx).trans (ht.1 _ hx)⟩
  obtain ⟨j,hj,he⟩ := h₁.complex hr
  obtain ⟨h,hp,hf⟩ := lift_third_with H hr ht hj he
  exact ⟨j,h,hp,he,hf⟩

end Disk
end TranslationODE
end Heat.Flows
