module

public import Heat.Flows.TranslationSpeedThird
public import Heat.Flows.TranslationSpeedFourth
public import Heat.Flows.TranslationLawDisjoint

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace TranslationODE
open Heat.Helmholtz hiding speed
open Heat.Weighted
open Quadratic FiniteHeat
open Moving.Spatial (speed speed_analytic)
open scoped ContDiff

namespace Spatial
variable {B U : Set Point} {p x y o : Point} {ρ δ : ℝ} {a b f g : Scalar}
  {I : Set ℝ} {u : ℝ → Scalar} {k d : ℝ}

namespace Axial
variable (H : Axial (ball p ρ) a b)
include H

/-- Local translation rigidity automatically precludes zeros of the
horizontal speed and singularities of the log-speed parameter. -/
theorem good (hs : Snapshot.System (ball p ρ) I a b u) (hi : IsPreconnected I)
    (hv : Varying (ball p ρ) a) : Good (ball p ρ) a := by
  obtain ⟨o,δ,hδ,he,hc,ht⟩ := H.local_alternatives hs hi hv
  rcases ht with ⟨k,d,hk,ht⟩|⟨k,hk,ht⟩
  · exact H.third_good hδ he hc hk ht
  exact H.fourth_good hδ he hc hk ht

theorem models (hs : Snapshot.System (ball p ρ) I a b u) (hi : IsPreconnected I)
    (hv : Varying (ball p ρ) a) : Models (ball p ρ) a b := by
  obtain ⟨ha,he⟩ := H.adapted hs.conn (H.good hs hi hv)
  have hr : 0 < ρ := by obtain ⟨_,hx,_⟩ := hv; exact hx.1
  exact he.models (ha.models hr (he.system ha.chart hs) hi)

open Transnormal.RadialModes

/-- No normalization or nonvanishing condition on the second
coordinate beyond regularity of the starting label pair. -/
theorem classification (hv : Varying (ball p ρ) a) (hi : IsOpen I) (hj : IsConnected I) :
    ((∃ u, Snapshot.System (ball p ρ) I a b u) ↔ Models (ball p ρ) a b) ∧
      ((∃ v, Realizes (ball p ρ) a b v) ↔ Models (ball p ρ) a b) := by
  have h₁ : (∃ u, Snapshot.System (ball p ρ) I a b u) → Models (ball p ρ) a b :=
    fun ⟨_,hs⟩ => H.models hs hj.isPreconnected hv
  have h₂ : (∃ v, Realizes (ball p ρ) a b v) → (∃ u, Snapshot.System (ball p ρ) I a b u) :=
    fun ⟨v,hw⟩ => ⟨v,(hw I hi hj.nonempty).1⟩
  have hb : (ball p ρ).Nonempty := by obtain ⟨x,hx,_⟩ := hv; exact ⟨x,hx⟩
  have h₃ : Models (ball p ρ) a b → ∃ v, Realizes (ball p ρ) a b v :=
    fun hm => hm.realize H.chart ⟨hb,preconnected_ball _ _⟩
  exact ⟨⟨h₁,h₂ ∘ h₃⟩,⟨h₁ ∘ h₂,h₃⟩⟩

end Axial

end Spatial
end TranslationODE
end Heat.Flows
