module

public import Heat.Flows.ShearThirdGlobal
public import Heat.Flows.ShearFourthInvariant
public import Heat.Flows.UnitNormalCoincide

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed

namespace Spatial
open Heat.Helmholtz FiniteHeat Transnormal Quadratic TranslationODE
variable {A : Labels → Point} {W V : Labels → Labels}
  {a b : ℝ → ℝ} {r s : Scalar} {p : Point} {ρ : ℝ} {I : Set ℝ} {u : ℝ → Scalar}

namespace Directed

/-- Global translation normal-form classification on a ball with
separated analytic translation velocities, without excluding zeros of
the velocities or axis points of the local polar branch. -/
theorem models_global (h : Directed (ball p ρ) r s A W V a b) (hr : 0 < ρ)
    (hu : Snapshot.System (ball p ρ) I r s u) (hi : IsPreconnected I) :
    TranslationODE.Models (ball p ρ) r s := by
  obtain ⟨x,ρ',F,hρ',hsub,H,hAd,hSame,halt⟩ := h.local_form_same hu hi
  rcases halt with ⟨k,d,hk,h3⟩|⟨k,hk,h4⟩
  · exact Or.inl (h.third_geometry hr hρ' hsub H hAd hSame hk h3)
  exact Or.inr (h.fourth_geometry hρ' hsub H hAd hSame hk h4)

/-- Global classification for any regular orthogonal vertical line
chart on a ball: either one of the four transnormal models or one of
the two global translation families (T3 or T4). -/
theorem models_or_translation (h : LineChart (ball p ρ) r s A vertical W V)
    (ho : ∀ y ∈ ball p ρ, gradient r y ⬝ᵥ gradient s y = 0)
    (hr : 0 < ρ) (hu : Snapshot.System (ball p ρ) I r s u) (hi : IsPreconnected I) :
    Vertical.Models p ρ r s ∨ TranslationODE.Models (ball p ρ) r s := by
  rcases on_ball h ho hr hu hi with hv | ⟨R,a,b,hD,hS⟩
  · exact Or.inl hv
  have hm := hD.models_global hr hS hi
  refine Or.inr ?_
  have hB : R.act ⁻¹' ball p ρ = ball (R.rev.act p) ρ := R.pull_ball p ρ
  have hpre (S : Motion) : (R.comp S).act ⁻¹' ball p ρ = S.act ⁻¹' ball (R.rev.act p) ρ := by
    ext z; rw [mem_preimage,mem_preimage,Motion.comp_act,← hB]; rfl
  rcases hm with ⟨S,k,l,C,F,ζ,hF,hs⟩|⟨S,k,θ,hk,hθ,hs⟩
  · refine Or.inl ⟨R.comp S,k,l,C,F,ζ,?_,?_⟩
    · rwa [hpre S]
    · intro y hy z hz
      rw [hpre S] at hy hz
      simpa [Motion.comp_act] using hs y hy z hz
  · refine Or.inr ⟨R.comp S,k,θ,hk,?_,?_⟩
    · rwa [hpre S]
    · intro y hy z hz
      rw [hpre S] at hy hz
      simpa [Motion.comp_act] using hs y hy z hz

/-- On a regular orthogonal vertical line chart on a ball admitting a
spanning arc solution, every classical arc solution automatically
agrees on full fibres (including non-spanning solutions). -/
theorem coincide_global (h : LineChart (ball p ρ) r s A vertical W V)
    (ho : ∀ y ∈ ball p ρ, gradient r y ⬝ᵥ gradient s y = 0)
    (hr : 0 < ρ) (hu : Snapshot.System (ball p ρ) I r s u) (hi : IsPreconnected I)
    {J : Set ℝ} {v : ℝ → Scalar} (hJ : IsOpen J) (hv : ClassicalOn (ball p ρ) J v) :
    (∀ t ∈ J, basicOnArcs r s (ball p ρ) (v t)) ↔
      ∀ t ∈ J, basicOnFibres r s (ball p ρ) (v t) := by
  rcases models_or_translation h ho hr hu hi with hm | hm
  · exact Vertical.coincide h ho hr hm hJ hv
  refine ⟨fun hb t ht => ?_,fun hb t ht => on_components (hb t ht)⟩
  obtain ⟨δ,hδ,hs⟩ := Metric.isOpen_iff.mp hJ t ht
  have hS : solves (ball p ρ) (arcs (ball p ρ) r s) (Metric.ball t δ) v :=
    ⟨⟨fun _ hq => hv.heat _ (hs hq),fun _ hq => hv.field _ (hs hq),
      fun _ hq => hv.grad _ (hs hq),fun _ hq => hv.lap _ (hs hq)⟩,
      fun _ hq => arcs_iff.mpr (hb _ (hs hq))⟩
  have hj : IsConnected (Metric.ball t δ) :=
    ⟨⟨_,Metric.mem_ball_self hδ⟩,(convex_ball t δ).isPreconnected⟩
  have hsol := hm.solutions (open_ball p ρ) ⟨⟨p,mem_ball hr⟩,preconnected_ball p ρ⟩
    Metric.isOpen_ball hj Six.Pencil.Fits.arc
  exact ((hsol.2 v).mp hS).2 _ (Metric.mem_ball_self hδ)

end Directed
end Spatial
end Moving
end Heat.Flows
