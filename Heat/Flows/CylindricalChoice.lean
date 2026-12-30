module

public import Heat.Flows.CylindricalOblique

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

/-- The two cylindrical alternatives. The first uses a monotone change
of transverse label. The second is the direction of a shifted height
and a horizontal linear function divided by the radial coordinate. -/
def Forms (B : Set Point) (b θ : Scalar) :=
  SeparableForm B b θ ∨ ∃ R : Oblique.Placement, Oblique.Direction B b R

theorem Patch.necessary (h : Patch B b) (hg : Polar.Branch B θ)
    (hu : Snapshot.System B I r b u) (hx : x ∈ B) : Forms B b θ := by
  by_cases hs : FlatLaw B b
  · exact Or.inl (hs.form h hg hu hx)
  exact Or.inr (h.direction hg hu hs)

theorem Forms.realizes (hf : Forms (ball o ρ) b (Polar.angle o)) (h : Patch (ball o ρ) b)
    (hr : 0 < ρ) : ∃ v, RadialModes.Realizes (ball o ρ) r b v := by
  rcases hf with ⟨H,μ,ν,η,ε,ha,_,hd,hw,_⟩|⟨R,hd⟩
  · have hg := Polar.branch hr ((Polar.axis_iff hr).mp h.positive)
    exact sufficient h hg (preconnected_ball _ _) (mem_ball hr) ha hd hw
  exact ⟨_,hd.realizes h hr⟩

end Circular
end Transnormal
end Heat.Flows
