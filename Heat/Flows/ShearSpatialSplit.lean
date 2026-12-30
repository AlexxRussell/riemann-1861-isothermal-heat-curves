module

public import Heat.Flows.ShearSpatialWitness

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

open Transnormal
variable {A : Labels → Point} {W V : Labels → Labels}

namespace Vertical
variable (h : LineChart B r s A vertical W V)
include h

/-- On a connected spatial set the same direction works everywhere.
If no such direction exists the first label is transnormal throughout. -/
theorem split (ho : ∀ y ∈ B, gradient r y ⬝ᵥ gradient s y = 0)
    (hu : Snapshot.System B I r s u) (hi : IsPreconnected I) :
    (∀ y ∈ B, Depends r (speed r) y) ∨ ∃ v, Projects B r s v := by
  by_cases he : ∃ v, Projects B r s v
  · exact .inr he
  exact .inl (fun _ hy => (alternatives h ho hu hi hy).resolve_right he)

end Vertical

end Spatial

end Moving
end Heat.Flows
