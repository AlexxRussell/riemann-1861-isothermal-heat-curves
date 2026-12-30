module

public import Heat.Flows.TranslationDiskFactors
public import Heat.Flows.TranslationDiskNormalize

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

/-- Literal third family after a fixed rotation about the vertical
axis. In particular a single entire primitive works for the whole ball. -/
def ThirdForm (p : Point) (ρ : ℝ) (a b : Scalar) (k d : ℝ) : Prop :=
  ∃ (R : Motion) (F ζ : ℂ → ℂ) (D : ℂ),
    Inverse (ball (R.rev.act p) ρ) (exp (-(d/k))) k D F ζ ∧
      ∀ x ∈ ball (R.rev.act p) ρ, level ζ x = a (R.act x) ∧
        label D k ζ x = b (R.act x) + d/k

theorem third (H : Adapted (ball p ρ) a b) (hr : 0 < ρ) (hk : k ≠ 0)
    (ht : Third (ball p ρ) a b k d) : ThirdForm p ρ a b k d := by
  obtain ⟨j,h,hp,hj,hh⟩ := lift_third H hr ht
  obtain ⟨A,D,hA,hD,h₀,h₁,h₂⟩ := hp.factors hk
  obtain ⟨R,F,ζ,hF,hζ,hZ⟩ := normalize hr hA hk hD hp.left h₁
  rw [h₀] at hF
  refine ⟨R,F,ζ,D,hF,?_⟩
  intro x hx
  have hm := mem R hx
  constructor
  · have he := hj hm
    rw [horizontal_eq,hZ,real_eq] at he
    rw [level,real_eq,hζ,← he]
    ring
  rw [Conformal.label,real_eq,Function.comp_apply,hζ,h₂ _ (projection hm),hh hm,real_eq]

end Disk
end TranslationODE
end Heat.Flows
