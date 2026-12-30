module

public import Heat.Flows.TranslationSpeedVariation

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
variable (H : Axial B a b)
include H

/-- Normalization uses full fibres even though the original
metric assumptions are only made on connected arcs. -/
theorem adapted (hc : IsPreconnected B) (hg : Good B a) :
    Adapted B a (logarithm a) ∧ Same B a b a (logarithm a) := by
  obtain ⟨F,hF⟩ := H.change hc hg
  refine ⟨⟨H.dom,H.first,fun _ hx => logarithm_analytic (H.first _ hx) (hg _ hx).1,
    (H.log_chart hg hF).reg,H.translation,fun _ hx => H.log_fixed hx (hg _ hx).1,
    ?_,H.log_mix hF,(hF.same a).basic H.drift,fun _ hs ho _ hx => H.log_rank hg hF hs ho hx⟩,
    hF.same a⟩
  intro x hx
  rw [logarithm_sq (hg _ hx).1,square,speed]
  ring

lemma system (hs : Snapshot.System B I a b u) (hg : Good B a) :
    Adapted B a (logarithm a) ∧ Snapshot.System B I a (logarithm a) u := by
  obtain ⟨ha,he⟩ := H.adapted hs.conn hg
  exact ⟨ha,he.system ha.chart hs⟩

end Axial

end Spatial
end TranslationODE
end Heat.Flows
