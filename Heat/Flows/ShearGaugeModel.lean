module

public import Heat.Flows.ShearGaugeVary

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

lemma Clock.restrict {D : Set ℝ} (H : Clock a F J) (he : D ⊆ J) : Clock a F D :=
  ⟨H.analytic.mono he,fun _ hx => H.velocity _ (he hx),H.injective.mono he⟩

/-- The original labels belong to one of the two translation families
on any ball where neither scalar velocity vanishes. -/
theorem models (h : Directed (ball p ρ) r s A W V a b)
    (hu : Snapshot.System (ball p ρ) I r s u) (hi : IsPreconnected I)
    (ha : ∀ x ∈ ball p ρ, a (r x) ≠ 0) (hb : ∀ x ∈ ball p ρ, b (s x) ≠ 0) :
    TranslationODE.Models (ball p ρ) r s := by
  obtain ⟨F,G,H,L⟩ := h.clocks hu.conn ha hb
  have he := same H L
  exact he.models ((h.axial H L).models (he.system (h.chart H L) hu) hi (h.varying H))

end Directed
end Spatial
end Moving
end Heat.Flows
