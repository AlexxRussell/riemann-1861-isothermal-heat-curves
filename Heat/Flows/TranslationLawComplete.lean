module

public import Heat.Flows.TranslationLawGeometry

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace TranslationODE
open Heat.Helmholtz Transnormal.Translation Transnormal.RadialModes
open Quadratic Bivariate FiniteHeat
open scoped ContDiff

variable {B U D : Set Point} {p x y : Point} {ρ : ℝ} {a b f g r s : Scalar}
  {I : Set ℝ} {u v : ℝ → Scalar} {E : Point → Point → Prop} {R : Motion}

variable {P : Model} {k d l : ℝ} {ζ F : ℂ → ℂ} {C : ℂ}

theorem ThirdGeometry.complete (h : ThirdGeometry B a b)
    (ho : IsOpen B) (hc : IsConnected B) :
    ∃ (R : Motion) (k l : ℝ) (C : ℂ) (F ζ : ℂ → ℂ)
        (hF : Conformal.Inverse (R.act ⁻¹' B) l k C F ζ),
      Same (R.act ⁻¹' B) (a ∘ R.act) (b ∘ R.act) (Conformal.level ζ) (Conformal.label C k ζ) ∧
      Complete B a b (field R (third l k hF.scale.ne' hF.frequency)
        (Conformal.level ζ) (Conformal.label C k ζ)) := by
  obtain ⟨R,k,l,C,F,ζ,hF,he⟩ := h
  exact ⟨R,k,l,C,F,ζ,hF,he,Presentation.complete ⟨hF.branch.chart,he⟩ ho hc⟩

theorem FourthGeometry.complete (h : FourthGeometry B a b)
    (ho : IsOpen B) (hc : IsConnected B) :
    ∃ (R : Motion) (k : ℝ) (θ : Scalar), k ≠ 0 ∧ Polar.Branch (R.act ⁻¹' B) θ ∧
      Same (R.act ⁻¹' B) (a ∘ R.act) (b ∘ R.act) (Helix.scaled k θ) (Helix.level k) ∧
      Complete B a b (field R (fourth (k^2)) (Helix.scaled k θ) (Helix.level k)) := by
  obtain ⟨R,k,θ,hk,hθ,he⟩ := h
  exact ⟨R,k,θ,hk,hθ,he,Presentation.complete ⟨Helix.chart hθ hk,he⟩ ho hc⟩

theorem Models.complete (h : Models B a b) (ho : IsOpen B) (hc : IsConnected B) :
    ∃ G, Complete B a b G := by
  rcases h with h|h
  · obtain ⟨_,_,_,_,_,_,_,_,hg⟩ := h.complete ho hc
    exact ⟨_,hg⟩
  obtain ⟨_,_,_,_,_,_,hg⟩ := h.complete ho hc
  exact ⟨_,hg⟩

theorem Models.solutions (h : Models B a b) (ho : IsOpen B) (hc : IsConnected B)
    (hi : IsOpen I) (hj : IsConnected I) (he : Six.Pencil.Fits B a b E) :
    Dimension B I (solves B E I) 4 ∧
      ∀ v, solves B E I v ↔ solves B (fibres a b) I v := by
  obtain ⟨G,hG⟩ := h.complete ho hc
  exact ⟨(hG I hi hj E he).1,fun v => ((hG I hi hj E he).2.2 v).trans
    ((hG I hi hj _ Six.Pencil.Fits.full).2.2 v).symm⟩

end TranslationODE
end Heat.Flows
