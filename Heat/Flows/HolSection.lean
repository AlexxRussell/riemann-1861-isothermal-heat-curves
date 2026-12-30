module

public import Heat.Flows.HolClosed

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Hol
open Quadratic Split Bivariate
open scoped ContDiff

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {φ : X → Y} {D : Y → Y →L[ℝ] ℝ} {x : X} {y : Y}


lemma recover {g : X → ℝ} {F : Y → ℝ} {σ : Y → X}
    (hg : HasFDerivAt g (back φ D (σ y)) (σ y))
    (hp : DifferentiableAt ℝ φ (σ y)) (hs : DifferentiableAt ℝ σ y)
    (he : φ ∘ σ =ᶠ[𝓝 y] id) (hf : F =ᶠ[𝓝 y] g ∘ σ) :
    HasFDerivAt F (D y) y := by
  have h₁ : φ (σ y) = y := he.self_of_nhds
  have h₂ : (fderiv ℝ φ (σ y)).comp (fderiv ℝ σ y) = ContinuousLinearMap.id ℝ Y := by
    rw [←fderiv_comp y hp hs,he.fderiv_eq]
    exact fderiv_id
  have hd := hg.comp y hs.hasFDerivAt
  apply (hd.congr_of_eventuallyEq hf).congr_fderiv
  unfold back
  rw [Function.comp_apply,h₁,ContinuousLinearMap.comp_assoc,h₂]
  rfl

/-- A segment that traverses its projected path in both directions
has zero integral against every pullback one-form. -/
lemma same_endpoints {g : X → ℝ} {σ τ : ℝ → X}
    (hσ : ∀ s ∈ Icc (0:ℝ) 1, HasFDerivAt g (back φ D (σ s)) (σ s))
    (hτ : ∀ s ∈ Icc (0:ℝ) 1, HasFDerivAt g (back φ D (τ s)) (τ s))
    (hp : ∀ s ∈ Icc (0:ℝ) 1, DifferentiableAt ℝ φ (σ s))
    (hq : ∀ s ∈ Icc (0:ℝ) 1, DifferentiableAt ℝ φ (τ s))
    (hs : Differentiable ℝ σ) (ht : Differentiable ℝ τ)
    (he : φ ∘ σ = φ ∘ τ) (hm : σ (1/2) = τ (1/2)) :
    g (σ 0) = g (τ 0) := by
  let H := fun s => g (σ s) - g (τ s)
  have hd (s) (hs' : s ∈ Icc (0:ℝ) 1) : HasDerivAt H 0 s := by
    have h₁ := path_derivative (hσ s hs') (hp s hs') (hs s)
    have h₂ := path_derivative (hτ s hs') (hq s hs') (ht s)
    have hh : φ (σ s) = φ (τ s) := congrFun he s
    rw [he,hh] at h₁
    exact (h₁.sub h₂).congr_deriv (sub_self _)
  have h := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := H) (f' := fun _ => 0) (C := 0) (fun _ hu => (hd _ hu).hasDerivWithinAt)
    (fun _ _ => le_of_eq (norm_zero)) (x := 1/2) (y := 0) (by norm_num) (by norm_num)
  have h₀ : H (1/2) = 0 := by simp only [H,hm,sub_self]
  rw [h₀,sub_zero,zero_mul] at h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

end Hol
end Heat.Flows
