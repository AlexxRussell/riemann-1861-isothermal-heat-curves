module

public import Heat.Flows.TranslationLawComplete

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

theorem Models.realize (h : Models B a b) (hb : Snapshot.Chart B a b)
    (hc : IsConnected B) : ∃ v, Realizes B a b v := by
  rcases h with ⟨R,k,l,C,F,ζ,hF,he⟩|⟨R,k,θ,hk,hθ,he⟩
  · let P : Presentation B a b R (third l k hF.scale.ne' hF.frequency)
        (Conformal.level ζ) (Conformal.label C k ζ) := ⟨hF.branch.chart,he⟩
    exact ⟨_,P.realizes hb (fun _ hi hn =>
      hF.branch.witness (Presentation.connected R hc) hi hn)⟩
  let P : Presentation B a b R (fourth (k^2))
      (Helix.scaled k θ) (Helix.level k) := ⟨Helix.chart hθ hk,he⟩
  exact ⟨_,P.realizes hb (fun _ hi hn =>
    fourth_system (Helix.chart hθ hk) (Presentation.connected R hc) hi hn (pow_ne_zero _ hk))⟩

theorem Models.coincide (h : Models B a b) (ho : IsOpen B) (hc : IsConnected B)
    (hi : IsOpen I) (hu : ClassicalOn B I u) :
    (∀ t ∈ I, basicOnArcs a b B (u t)) ↔ ∀ t ∈ I, basicOnFibres a b B (u t) := by
  refine ⟨fun hv t ht => ?_,fun hv t ht => on_components (hv _ ht)⟩
  obtain ⟨δ,hδ,hs⟩ := Metric.isOpen_iff.mp hi t ht
  have h₁ : solves B (arcs B a b) (Metric.ball t δ) u :=
    ⟨⟨fun _ hq => hu.heat _ (hs hq),fun _ hq => hu.field _ (hs hq),
      fun _ hq => hu.grad _ (hs hq),fun _ hq => hu.lap _ (hs hq)⟩,
      fun _ hq => arcs_iff.mpr (hv _ (hs hq))⟩
  have hj : IsConnected (Metric.ball t δ) :=
    ⟨⟨_,Metric.mem_ball_self hδ⟩,(convex_ball t δ).isPreconnected⟩
  exact (((h.solutions ho hc Metric.isOpen_ball hj Six.Pencil.Fits.arc).2 _).mp h₁).2
    _ (Metric.mem_ball_self hδ)

lemma Spatial.Adapted.chart (h : Spatial.Adapted B a b) : Snapshot.Chart B a b :=
  ⟨h.dom,fun _ hx => (h.first _ hx).contDiffAt,
    fun _ hx => (h.second _ hx).contDiffAt,h.regular⟩


end TranslationODE
end Heat.Flows
