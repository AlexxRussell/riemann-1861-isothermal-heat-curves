module

public import Heat.Flows.TranslationLawRanks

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

theorem Spatial.Adapted.models (h : Spatial.Adapted (ball p ρ) a b) (hr : 0 < ρ)
    (hs : Snapshot.System (ball p ρ) I a b u) (hi : IsPreconnected I) :
    Models (ball p ρ) a b := by
  rcases Disk.classification h hr hs hi with ⟨_,_,_,ht⟩|⟨_,hk,ht⟩
  · exact Or.inl ht.geometry
  exact Or.inr (ht.geometry hk)

/-- On a ball, one spanning arc solution on a time interval is
equivalent both to geometric membership and to the existence of
one spanning full-fibre solution on all open time sets at once. -/
theorem Spatial.Adapted.classification (h : Spatial.Adapted (ball p ρ) a b) (hr : 0 < ρ)
    (hi : IsOpen I) (hj : IsConnected I) :
    ((∃ u, Snapshot.System (ball p ρ) I a b u) ↔ Models (ball p ρ) a b) ∧
      ((∃ v, Realizes (ball p ρ) a b v) ↔ Models (ball p ρ) a b) := by
  have h₁ : (∃ u, Snapshot.System (ball p ρ) I a b u) → Models (ball p ρ) a b :=
    fun ⟨_,hs⟩ => h.models hr hs hj.isPreconnected
  have h₂ : (∃ v, Realizes (ball p ρ) a b v) → (∃ u, Snapshot.System (ball p ρ) I a b u) :=
    fun ⟨v,hv⟩ => ⟨v,(hv I hi hj.nonempty).1⟩
  have h₃ : Models (ball p ρ) a b → ∃ v, Realizes (ball p ρ) a b v :=
    fun hm => hm.realize h.chart ⟨⟨_,mem_ball hr⟩,preconnected_ball _ _⟩
  exact ⟨⟨h₁,h₂ ∘ h₃⟩,⟨h₁ ∘ h₂,h₃⟩⟩

end TranslationODE
end Heat.Flows
