module

public import Heat.Flows.SpeedDifferentiate

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Speed
variable {K : Type*} [Field K]
variable {T R D : Derivation ℤ K K} {x y z u v w a b c l p q s t : K}

lemma Scaling.linear_obstruction [CharZero K] (h : Scaling T D u p)
    (hp : Second T u p (D p) (-2) 4 4) (hx : First T u p 0 16 12) : False := by
  have hd := h.differentiate_linear hp hx
  rw [map_zero] at hd
  have hh := hx.resultant hd h.coord
  norm_num at hh

lemma Scaling.quadratic_obstruction [CharZero K] (h : Scaling T D u p)
    (hp : Second T u p (D p) 2 7 4) (hx : Second T u p 0 4 (-30) (-24)) :
    False := by
  have hd := h.differentiate hp hx
  rw [map_zero] at hd
  apply quadratic_disjoint h.coord hx
  norm_num at hd
  exact hd

end Speed
end Heat.Flows
