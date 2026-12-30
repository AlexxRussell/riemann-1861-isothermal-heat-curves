module

public import Heat.Flows.CylindricalSeparable
public import Heat.Flows.ObliqueComplete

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

variable {P Q : Labels → ℝ} {H : ℝ → ℝ} {o : Point} {ρ : ℝ}
open Heat.Helmholtz.Fiber.Envelope

open Oblique

theorem Patch.direction (h : Patch B b) (hg : Polar.Branch B θ)
    (hu : Snapshot.System B I r b u) (hs : ¬FlatLaw B b) :
    ∃ R : Placement, Direction B b R := by
  unfold FlatLaw at hs
  push Not at hs
  obtain ⟨x,hx,C,D,hl,hd⟩ := hs
  obtain ⟨U,ht,hc,hx',hj⟩ := hl.restrict h hx
  have hb := Oblique.branch_subset hg hj.dom ht
  have hv := Oblique.system_subset hu hj.dom hc ht
  obtain ⟨y,R,H,hy,hn,ha,he⟩ := hj.direction hb hv hx' hd
  have hw := continue_alignment h hu.conn (ht hy) ha he
  have ho (z) (hz : z ∈ B) : R.off z := by
    by_cases hk : R.lat z = 0
    · exact Or.inr (avoid h hz hw hk)
    exact Or.inl hk
  obtain ⟨hf,hg'⟩ := local_descent h (ht hy) hn ha he
  exact ⟨R,ho,propagate_factor h hu.conn (ht hy)
    (fun _ hz => Placement.sine_analytic (h.positive _ hz) (ho _ hz)) hf,
    propagate_factor h hu.conn (ht hy)
    (fun _ hz => Placement.cosine_analytic (h.positive _ hz) (ho _ hz)) hg'⟩

end Circular
end Transnormal
end Heat.Flows
