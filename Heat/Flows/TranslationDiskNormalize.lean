module

public import Heat.Flows.TranslationDiskInverse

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

/-- Remove the unit complex factor in the first derivative by rotating
the physical coordinates. -/
lemma normalize {k : ℝ} {A D : ℂ} (hr : 0 < ρ) (hA : A ≠ 0)
    (hk : k ≠ 0) (hD : D ≠ 0) (ha : AnalyticOnNhd ℂ j (disk p ρ))
    (he : ∀ z ∈ disk p ρ, deriv j z = A * Complex.exp (symbol D k (j z))) :
    ∃ (R : Motion) (F ζ : ℂ → ℂ),
      Inverse (ball (R.rev.act p) ρ) ‖A‖ k D F ζ ∧
        (∀ x, ζ (plane x) = j (plane (R.act x))) ∧ (∀ x, Heat.Weighted.Z (R.act x) = Heat.Weighted.Z x) := by
  let u := (‖A‖:ℂ)/A
  have h₀ := norm_pos_iff.mpr hA
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_norm,div_self h₀.ne']
  obtain ⟨R,hP,hZ⟩ := motion u 0 hu
  let ζ := fun z => j (u*z)
  have hh (z) (hz : z ∈ disk (R.rev.act p) ρ) : AnalyticAt ℂ ζ z :=
    (ha _ (rotate hP hz)).comp (analyticAt_const.mul analyticAt_id)
  have hd (z) (hz : z ∈ disk (R.rev.act p) ρ) :
      deriv ζ z = (‖A‖:ℂ)*Complex.exp (symbol D k (ζ z)) := by
    have ht := (ha _ (rotate hP hz)).differentiableAt.hasDerivAt.comp z
      ((hasDerivAt_id' z).const_mul u)
    rw [show deriv ζ z = _ from ht.deriv,he _ (rotate hP hz)]
    unfold ζ u
    field_simp
  obtain ⟨F,hF⟩ := inverse hr h₀ hk hD hh hd
  exact ⟨R,F,ζ,hF,fun x => by rw [hP,add_zero],hZ⟩

end Disk
end TranslationODE
end Heat.Flows
