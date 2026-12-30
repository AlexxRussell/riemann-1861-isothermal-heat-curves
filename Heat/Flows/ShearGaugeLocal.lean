module

public import Heat.Flows.ShearGaugeWindow

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed

namespace Spatial
open Heat.Helmholtz FiniteHeat
open Heat.Helmholtz.Null (germ germ_eq germ_ne germ_zero germ_add germ_mul Frac)
variable {o : Point} {r s f g q c : Scalar} {B U : Set Point} {I : Set ℝ} {u : ℝ → Scalar}

open Transnormal Quadratic
variable {A : Labels → Point} {W V : Labels → Labels} {v : Point}
  {a b : ℝ → ℝ} {x y p : Point} {ρ : ℝ}

namespace Directed
variable {F G : ℝ → ℝ} {J : Set ℝ} {t k : ℝ}

variable (h : Directed B r s A W V a b)
include h

open TranslationODE.Spatial

theorem local_form (hu : Snapshot.System B I r s u) (hi : IsPreconnected I) :
    ∃ x ρ F, 0 < ρ ∧ ball x ρ ⊆ B ∧ Clock a F (r '' ball x ρ) ∧
      Adapted (ball x ρ) (F ∘ r) (logarithm (F ∘ r)) ∧
      ((∃ k d, k ≠ 0 ∧ Third (ball x ρ) (F ∘ r) (logarithm (F ∘ r)) k d) ∨
        ∃ k, k ≠ 0 ∧ Fourth (ball x ρ) (F ∘ r) (logarithm (F ∘ r)) k) := by
  obtain ⟨p,δ,_,hs,h₀,ha,hb⟩ := h.active_ball
  have hc := Circular.Oblique.system_subset hu (open_ball _ _) (preconnected_ball _ _) hs
  obtain ⟨F,G,H,L⟩ := h₀.clocks hc.conn ha hb
  obtain ⟨x,ρ,hρ,ht,h₁,h₂⟩ := (h₀.axial H L).local_alternatives
    ((same H L).system (h₀.chart H L) hc) hi (h₀.varying H)
  exact ⟨x,ρ,F,hρ,ht.trans hs,H.restrict (image_mono ht),h₁,h₂⟩

end Directed
end Spatial
end Moving
end Heat.Flows
