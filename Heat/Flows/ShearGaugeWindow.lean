module

public import Heat.Flows.ShearGaugeModel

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

theorem local_models (hu : Snapshot.System B I r s u) (hi : IsPreconnected I) :
    ∃ x ρ, 0 < ρ ∧ ball x ρ ⊆ B ∧ TranslationODE.Models (ball x ρ) r s := by
  obtain ⟨x,ρ,hρ,hs,h₀,ha,hb⟩ := h.active_ball
  have hc := Circular.Oblique.system_subset hu (open_ball _ _) (preconnected_ball _ _) hs
  exact ⟨x,ρ,hρ,hs,h₀.models hc hi ha hb⟩

end Directed
end Spatial
end Moving
end Heat.Flows
