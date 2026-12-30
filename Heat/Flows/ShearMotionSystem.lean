module

public import Heat.Flows.ShearMotionRotate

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
variable (R : Motion) (h : LineChart B r s A vertical W V)

/-- Outside the transnormal families the original ball can be rotated
to a chart with separated analytic translation velocities. -/
theorem on_ball (h : LineChart (ball p ρ) r s A vertical W V)
    (ho : ∀ y ∈ ball p ρ, gradient r y ⬝ᵥ gradient s y = 0)
    (hr : 0 < ρ) (hu : Snapshot.System (ball p ρ) I r s u) (hi : IsPreconnected I) :
    Vertical.Models p ρ r s ∨
    ∃ (R : Motion) (a b : ℝ → ℝ),
      Directed (ball (R.rev.act p) ρ) (r ∘ R.act) (s ∘ R.act) A W V a b ∧
      Snapshot.System (ball (R.rev.act p) ρ) I (r ∘ R.act) (s ∘ R.act)
        (fun t => u t ∘ R.act) := by
  by_cases hm : ∃ x ∈ ball p ρ, Depends r (speed r) x
  · obtain ⟨x,hx,hx'⟩ := hm
    exact .inl (Vertical.models h ho hr hu hx hx')
  push Not at hm
  obtain ⟨R,a,b,h₀⟩ := straighten h ho hm hu hi ⟨_,mem_ball hr⟩
  rw [R.pull_ball] at h₀
  exact .inr ⟨R,a,b,h₀⟩

end Directed

end Spatial
end Moving
end Heat.Flows
