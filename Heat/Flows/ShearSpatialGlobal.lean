module

public import Heat.Flows.ShearSpatialSplit
public import Heat.Flows.UnitNormalModels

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
variable {p : Point} {ρ : ℝ}

namespace Vertical
variable (h : LineChart (ball p ρ) r s A vertical W V)
    (ho : ∀ y ∈ ball p ρ, gradient r y ⬝ᵥ gradient s y = 0) (hr : 0 < ρ)
include h ho hr

/-- Either one of the four transnormal families holds on the whole ball,
or one Cartesian direction acts on both labels and preserves the analytic
functions constant on the connected arcs. -/
theorem models_or_translation (hu : Snapshot.System (ball p ρ) I r s u)
    (hi : IsPreconnected I) : Models p ρ r s ∨ ∃ v, Projects (ball p ρ) r s v := by
  rcases alternatives h ho hu hi (mem_ball hr) with hn|ht
  · exact .inl (models h ho hr hu (mem_ball hr) hn)
  exact .inr ht

end Vertical

end Spatial

end Moving
end Heat.Flows
