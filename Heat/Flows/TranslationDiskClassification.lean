module

public import Heat.Flows.TranslationDiskPolar
public import Heat.Flows.TranslationDiskForm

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

/-- Literal fourth family up to an invertible change of labels.
The angle is one analytic branch, with no choice of cut required. -/
def FourthForm (p : Point) (ρ : ℝ) (a b : Scalar) (k : ℝ) : Prop :=
  ∃ (R : Motion) (θ : Scalar) (l d : ℝ),
    l ≠ 0 ∧ Polar.Branch (ball (R.rev.act p) ρ) θ ∧
      ∀ x ∈ ball (R.rev.act p) ρ, Helix.level k x = k*a (R.act x)-b (R.act x)-d ∧
        Helix.scaled k θ x = l * exp (-k*a (R.act x))

theorem fourth (H : Adapted (ball p ρ) a b) (hr : 0 < ρ) (hk : k ≠ 0)
    (ht : Fourth (ball p ρ) a b k) : FourthForm p ρ a b k := by
  obtain ⟨R,l,d,θ,hl,hθ,hZ,h₁,h₂⟩ := polar H hr hk ht
  refine ⟨R,θ,l,d,hl,hθ,fun x hx => ⟨?_,?_⟩⟩
  · have he := h₂ x hx
    rw [radius_eq,hZ] at he
    rw [Helix.level,Helix.axial]
    linarith
  rw [Helix.scaled,h₁,angleWeight,Function.comp_apply,Helix.weight,Helix.weight,
    horizontal_eq,hZ,mul_assoc,← Real.exp_add]
  congr 2
  ring

variable {I : Set ℝ} {u : ℝ → Scalar}

/-- From a spanning flow to one of the two global translation families,
using only the mixed product and the first drift as basic data. -/
theorem classification (H : Adapted (ball p ρ) a b) (hr : 0 < ρ)
    (hs : Snapshot.System (ball p ρ) I a b u) (hi : IsPreconnected I) :
    (∃ k d : ℝ, k ≠ 0 ∧ ThirdForm p ρ a b k d) ∨
      (∃ k : ℝ, k ≠ 0 ∧ FourthForm p ρ a b k) := by
  rcases H.alternatives hs hi (mem_ball hr) with ⟨k,d,hk,ht⟩|⟨k,hk,ht⟩
  · exact Or.inl ⟨k,d,hk,third H hr hk ht⟩
  exact Or.inr ⟨k,hk,fourth H hr hk ht⟩

end Disk
end TranslationODE
end Heat.Flows
