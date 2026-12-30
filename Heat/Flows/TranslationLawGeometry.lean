module

public import Heat.Flows.TranslationLawPresentation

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

/-- The geometric tests are independent of the choice of starting
labels. They impose no preferred parameterization on the fibres. -/
def ThirdGeometry (B : Set Point) (a b : Scalar) : Prop :=
  ∃ (R : Motion) (k l : ℝ) (C : ℂ) (F ζ : ℂ → ℂ),
    Conformal.Inverse (R.act ⁻¹' B) l k C F ζ ∧
      Same (R.act ⁻¹' B) (a ∘ R.act) (b ∘ R.act) (Conformal.level ζ) (Conformal.label C k ζ)

def FourthGeometry (B : Set Point) (a b : Scalar) : Prop :=
  ∃ (R : Motion) (k : ℝ) (θ : Scalar), k ≠ 0 ∧ Polar.Branch (R.act ⁻¹' B) θ ∧
    Same (R.act ⁻¹' B) (a ∘ R.act) (b ∘ R.act) (Helix.scaled k θ) (Helix.level k)

def Models (B : Set Point) (a b : Scalar) := ThirdGeometry B a b ∨ FourthGeometry B a b

theorem Disk.ThirdForm.geometry (h : Disk.ThirdForm p ρ a b k d) :
    ThirdGeometry (ball p ρ) a b := by
  obtain ⟨R,F,ζ,C,hF,he⟩ := h
  refine ⟨R,k,exp (-(d/k)),C,F,ζ,?_⟩
  rw [R.pull_ball]
  refine ⟨hF,?_⟩
  intro x hx y hy
  simp only [Function.comp_apply,(he _ hx).1,(he _ hx).2,(he _ hy).1,(he _ hy).2,
    add_left_inj]

theorem Disk.FourthForm.geometry (h : Disk.FourthForm p ρ a b k) (hk : k ≠ 0) :
    FourthGeometry (ball p ρ) a b := by
  obtain ⟨R,θ,l,d,hl,hθ,he⟩ := h
  refine ⟨R,k,θ,hk,?_⟩
  rw [R.pull_ball]
  refine ⟨hθ,?_⟩
  intro x hx y hy
  simp only [Function.comp_apply,(he _ hx).1,(he _ hx).2,(he _ hy).1,(he _ hy).2,
    mul_right_inj' hl,Real.exp_injective.eq_iff,mul_right_inj' (neg_ne_zero.mpr hk)]
  constructor
  · rintro ⟨h₁,h₂⟩
    simp [h₁,h₂]
  rintro ⟨h₁,h₂⟩
  rw [h₁] at h₂
  exact ⟨h₁,by linarith⟩

theorem Same.models (h : Same B a b f g) (hm : Models B f g) : Models B a b := by
  rcases hm with ⟨R,k,l,C,F,ζ,hF,he⟩|⟨R,k,θ,hk,hθ,he⟩
  · exact Or.inl ⟨R,k,l,C,F,ζ,hF,(h.pull (R := R) rfl).trans he⟩
  exact Or.inr ⟨R,k,θ,hk,hθ,(h.pull (R := R) rfl).trans he⟩

end TranslationODE
end Heat.Flows
