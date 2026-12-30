module

public import Heat.Flows.ShearSpatialChart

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

/-- The heat equation forces the transnormal or translation branch.
Only connected arcs of the fibres are used. -/
theorem alternatives (ho : ∀ y ∈ B, gradient r y ⬝ᵥ gradient s y = 0)
    (hu : Snapshot.System B I r s u) (hi : IsPreconnected I) (hx : o ∈ B) :
    Depends r (speed r) o ∨ ∃ v, Projects B r s v :=
  marked h ho hu.conn hx (hu.cyclic_mark hi (h.varies B Subset.rfl h.dom) hx (separate h hx))

end Vertical

end Spatial

end Moving
end Heat.Flows
