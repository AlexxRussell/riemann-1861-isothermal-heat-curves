module

public import Heat.Flows.SpeedResultant

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Speed
variable {K : Type*} [Field K]
variable {T R D : Derivation ℤ K K} {x y z u v w a b c l p q s t : K}

/-- The limiting affine relation fails the limiting Riccati equation. -/
lemma linear_disjoint [CharZero K] (hu : T u = 1)
    (h : First T u p 0 16 12) (k : Second T u p 0 (-2) 4 4) : False := by
  have hh := h.resultant k hu
  norm_num at hh

/-- The second case uses the derivative of a quadratic relation. The
two leading cancellations avoid assuming that any actual leading
coefficient on a fixed fibre is nonzero. -/
lemma quadratic_disjoint [CharZero K] (hu : T u = 1)
    (h : Second T u p 0 4 (-30) (-24)) (k : Third T u p 0 (-60) (-306) (-456) (-192)) :
    False := by
  have hh := (h.cancel (h.cancel_cubic k)).resultant h hu
  norm_num at hh

end Speed
end Heat.Flows
