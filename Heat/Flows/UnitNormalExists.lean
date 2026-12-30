module

public import Heat.Flows.UnitNormalModels

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed

open Focal

namespace Spatial
open Heat.Helmholtz Transnormal
open scoped ContDiff

variable {B U : Set Point} {r s f : Scalar} {x y : Point}
    {A : Labels → Point} {W V : Labels → Labels}

variable {I : Set ℝ} {u : ℝ → Scalar}

variable {a : Support} {F : ℝ → ℝ}

open Quadratic (Motion basicOnFibres)
open Transnormal.Surface FiniteHeat Transnormal.RadialModes

variable {p o d : Point} {ρ : ℝ} {E : Point → Point → Prop}

namespace Vertical
variable (h : LineChart (ball p ρ) r s A vertical W V)
    (ho : ∀ y ∈ ball p ρ, gradient r y ⬝ᵥ gradient s y = 0) (hr : 0 < ρ)
include h ho hr

theorem realize (hm : Models p ρ r s) :
    ∃ v, Realizes (ball p ρ) r s v := by
  have hc : Snapshot.Chart (ball p ρ) r s := ⟨h.dom,fun _ hx => (h.first _ hx).contDiffAt,
    fun _ hx => (h.second _ hx).contDiffAt,h.reg⟩
  rcases hm with ⟨d,F,hf,hg⟩|⟨o,F,hf,hg⟩|⟨o,d,F,hf,hd,hg⟩
  · have ht := hf.chart hc
    rw [plane_eq] at ht
    obtain ⟨v,hv⟩ := hg.realizes (preconnected_ball _ _) ht
    rw [← plane_eq] at hv
    exact ⟨v,hf.realizes hc hv⟩
  · have ht := hf.chart hc
    rw [sphere_eq] at ht
    obtain ⟨v,hv⟩ := hg.realizes (preconnected_ball _ _) (outside hf) ht
    rw [← sphere_eq] at hv
    exact ⟨v,hf.realizes hc hv⟩
  obtain ⟨v,hv⟩ := Cylindrical.realizes h ho hf hd hr hg
  exact ⟨v,hf.realizes hc hv⟩

/-- On a ball a single spanning heat flow which is only assumed constant
on arcs forces one spanning example valid on full fibres and all nonempty
open time sets at once. -/
theorem classification (hx : x ∈ ball p ρ) (hm : Depends r (speed r) x)
    (hi : IsOpen I) (hn : I.Nonempty) :
    ((∃ u, Snapshot.System (ball p ρ) I r s u) ↔ Models p ρ r s) ∧
    ((∃ v, Realizes (ball p ρ) r s v) ↔ Models p ρ r s) := by
  have hn₁ : (∃ u, Snapshot.System (ball p ρ) I r s u) → Models p ρ r s := by
    rintro ⟨u,hu⟩
    exact models h ho hr hu hx hm
  have hn₂ : (∃ v, Realizes (ball p ρ) r s v) → ∃ u, Snapshot.System (ball p ρ) I r s u := by
    rintro ⟨v,hv⟩
    exact ⟨v,(hv I hi hn).1⟩
  exact ⟨⟨hn₁,hn₂ ∘ realize h ho hr⟩,⟨hn₁ ∘ hn₂,realize h ho hr⟩⟩

end Vertical
end Spatial

end Moving
end Heat.Flows
