module

public import Heat.Flows.ObliqueCompare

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

namespace Oblique
variable {α β γ δ ρ σ τ : ℝ} {θ : Scalar}
  {P Q T G H : ℝ → ℝ}

variable {N : Relations}

local notation "z₀" => Heat.Weighted.Z
variable {G₀ : Labels → ℝ} {v q : Labels}

lemma system_subset (hu : Snapshot.System B I a b u) (ho : IsOpen U) (hc : IsPreconnected U)
    (hs : U ⊆ B) : Snapshot.System U I a b u := by
  have ht : ClassicalOn U I u :=
    ⟨fun _ hi _ hx => hu.heat.heat _ hi _ (hs hx),fun _ hi _ hx => hu.heat.field _ hi _ (hs hx),
      fun _ hi _ hx => hu.heat.grad _ hi _ (hs hx),fun _ hi _ hx => hu.heat.lap _ hi _ (hs hx)⟩
  refine ⟨hu.toChart.restrict ho hs,hc,hu.time,ht,?_,fun _ hx => hu.spans _ (hs hx)⟩
  intro t hi x hx y hy z hz
  exact hu.basic _ hi _ (hs hx) y (Snapshot.arc_subset hs hx hy) z (Snapshot.arc_subset hs hx hz)

lemma system_label (h : Patch B b) (hu : Snapshot.System B I r b u)
    (ha : AnalyticOnNhd ℝ H (b '' B)) (hn : ∀ s ∈ b '' B, 0 < deriv H s) :
    Snapshot.System B I r (H ∘ b) u := by
  obtain ⟨hk,he⟩ := h.change ha hn
  refine ⟨hk.chart,hu.conn,hu.time,hu.heat,?_,hu.spans⟩
  intro t ht y hy
  change basicOn (arc r (H ∘ b) B y) (u t)
  rw [← he _ hy]
  exact hu.basic t ht _ hy

lemma Model.constants (h : Model B b α k l) (hu : Snapshot.System B I r b u) (hx : x ∈ B) :
    k = 1 ∧ l = 0 := by
  obtain ⟨y,hy,hn⟩ := h.regular_radius hx
  have hc := pair_continuous (h.first _ hy).continuousAt (h.second _ hy).continuousAt
  obtain ⟨U,ho,hp,h₀,hh⟩ := neighborhood_ball ((h.dom.eventually_mem hy).and
    (hc.eventually ((denom_analytic α _).continuousAt.eventually_ne hn)))
  have hs : U ⊆ B := fun _ hz => (hh _ hz).1
  obtain ⟨F,G₀,he⟩ := (h.restrict ho hs).heat (system_subset hu ho hp hs)
    (fun _ hz => (hh _ hz).2) h₀
  exact NearHeat.constants he h.scale

end Oblique
end Circular
end Transnormal
end Heat.Flows
