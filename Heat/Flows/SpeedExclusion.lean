module

public import Heat.Flows.SpeedPrincipal

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Speed
variable {K : Type*} [Field K]
variable {T R D : Derivation ℤ K K} {x y z u v w a b c l p q s t : K}

variable {S : Data K}

/-- The rank-one connection equations with a varying w are inconsistent.
This argument treats both values of the normal acceleration without
dividing by that acceleration or choosing a principal curvature branch. -/
theorem exclusion [CharZero K] (h : Laws S) : False :=
  h.scaling.quadratic_obstruction h.p_top h.principal

end Speed
end Heat.Flows
