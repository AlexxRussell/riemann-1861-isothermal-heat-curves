module

public import Heat.Flows.CircularExact
public import Heat.Flows.SurfaceConverse

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Transnormal
open Quadratic Thermal Bivariate Split FiniteHeat Heat.Helmholtz
open scoped ContDiff

variable {B U : Set Point} {a b f : Scalar} {x : Point} {I J : Set ℝ} {u : ℝ → Scalar}
    {E : Point → Point → Prop} {A : Labels → Point} {W : Labels → Labels}
    {p : Labels} {F : Labels → ℝ} {t s : ℝ} {L M : ℝ → ℝ → ℝ}

namespace Circular
open Heat.Weighted Surface
variable {k l : ℝ} {C D : Labels → ℝ} {c d : ℝ → ℝ} {y : Point}

variable {θ : Scalar} {μ ν η ε : ℝ}
local notation "z₀" => Heat.Weighted.Z

theorem exact_form (h : Patch B b) (hg : Polar.Branch B θ)
    (hc : IsPreconnected B) (hx : x ∈ B) :
    SplitDrift B b μ ν η ε ↔ Form B b θ μ ν η ε :=
  ⟨fun hs => hs.normal h hg hc hx,fun hf => hf.split hg⟩

theorem Separable.necessary (h : Separable B b C D) (hg : Polar.Branch B θ)
    (hu : Snapshot.System B I r b u) (hx : x ∈ B) :
    ∃ (H : ℝ → ℝ) (μ ν η ε : ℝ), AnalyticOnNhd ℝ H (b '' B) ∧ StrictMonoOn H (b '' B) ∧
      (∀ s ∈ b '' B, 0 < deriv H s) ∧ Form B (H ∘ b) θ μ ν η ε ∧ ν*η = μ*ε ∧
      Transnormal.Cylinder B r (H ∘ b) μ ν η ε := by
  obtain ⟨H,ha,hi,hd,hk,hl⟩ := h.normalize hu hx
  obtain ⟨μ,ν,η,ε,hs⟩ := hk.split hu.conn hl hx
  exact ⟨H,μ,ν,η,ε,ha,hi,hd,hs.normal hk hg hu.conn hx,hs.compatible hk hg hx,hk.orthogonal hs⟩

theorem sufficient (h : Patch B b) (hg : Polar.Branch B θ) (hc : IsPreconnected B)
    (hx : x ∈ B) (ha : AnalyticOnNhd ℝ c (b '' B)) (hd : ∀ s ∈ b '' B, 0 < deriv c s)
    (hf : Form B (c ∘ b) θ μ ν η ε) :
    ∃ v, RadialModes.Realizes B r b v := by
  have hk : Patch B (c ∘ b) := ⟨(h.change ha hd).1,h.positive⟩
  have hs := hf.split hg
  obtain ⟨v,he⟩ := RadialModes.cylinder (hk.orthogonal hs) hc h.positive (hs.compatible hk hg hx)
  exact ⟨v,Surface.pullback h.chart he⟩

/-- On a ball off the axis, the canonical analytic angle satisfies
the branch hypothesis. The same result holds on any connected domain
carrying a branch. No connectedness of the transverse fibres is required. -/
theorem Separable.classification (h : Separable B b C D) (hg : Polar.Branch B θ)
    (hc : IsPreconnected B) (hx : x ∈ B) (hi : IsOpen I) (hn : I.Nonempty) :
    (∃ u, Snapshot.System B I r b u) ↔
      ∃ (H : ℝ → ℝ) (μ ν η ε : ℝ), AnalyticOnNhd ℝ H (b '' B) ∧
        (∀ s ∈ b '' B, 0 < deriv H s) ∧ Form B (H ∘ b) θ μ ν η ε := by
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨H,μ,ν,η,ε,ha,_,hd,hf,_⟩ := h.necessary hg hu hx
    exact ⟨H,μ,ν,η,ε,ha,hd,hf⟩
  rintro ⟨H,μ,ν,η,ε,ha,hd,hf⟩
  obtain ⟨v,hv⟩ := sufficient h.toPatch hg hc hx ha hd hf
  exact ⟨v,(hv I hi hn).1⟩

theorem Separable.solutions (h : Separable B b C D) (hg : Polar.Branch B θ)
    (hu : Snapshot.System B I r b u) (hx : x ∈ B) (he : Six.Pencil.Fits B r b E) :
    ∃ (H : ℝ → ℝ) (μ ν η ε : ℝ), Form B (H ∘ b) θ μ ν η ε ∧ ν*η = μ*ε ∧
      (∀ v, solves B E I v ↔ Solutions B I r (H ∘ b) (fun s => 1/s)
        (fun s => μ/s^2 + ν) (fun s => η/s^2 + ε) v) ∧
      ¬FiniteDimensional ℝ (Fields.space h.dom hu.time E) := by
  obtain ⟨H,μ,ν,η,ε,_,hi,_,hf,hw,hk⟩ := h.necessary hg hu hx
  have hn : I.Nonempty := by
    obtain ⟨t,ht,_⟩ := Snapshot.spanning_pair (hu.spans _ hx)
    exact ⟨t,ht⟩
  have hp := Surface.fits hi.injOn he
  exact ⟨H,μ,ν,η,ε,hf,hw,fun _ => Orthogonal.classification hk hu.conn hu.time hp,
    RadialModes.cylinder_dimension hk h.positive ⟨x,hx⟩ hu.time hn hp⟩

end Circular
end Transnormal
end Heat.Flows
