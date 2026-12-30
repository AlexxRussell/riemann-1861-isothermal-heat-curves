module

public import Heat.Flows.ShearMotionEither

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

/-- The unit direction has been rotated onto the third axis. The two
velocity functions are analytic on their full one-dimensional ranges. -/
structure Directed (B : Set Point) (r s : Scalar) (A : Labels → Point) (W V : Labels → Labels)
    (a b : ℝ → ℝ) : Prop extends LineChart B r s A vertical W V where
  perpendicular : ∀ x ∈ B, gradient r x ⬝ᵥ gradient s x = 0
  nonnormal : ∀ x ∈ B, ¬ Depends r (speed r) x
  left : AnalyticOnNhd ℝ a (r '' B)
  right : AnalyticOnNhd ℝ b (s '' B)
  first_velocity : ∀ x ∈ B, gradient r x 2 = a (r x)
  second_velocity : ∀ x ∈ B, gradient s x 2 = b (s x)
  active : ∃ x ∈ B, a (r x) ≠ 0 ∧ b (s x) ≠ 0

end Spatial
end Moving
end Heat.Flows
