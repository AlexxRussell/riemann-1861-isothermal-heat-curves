module

public import Heat.Flows.AdaptedParallel

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed


namespace Shear
open Developable Developable.Principal

variable [CharZero K] {U : Space K} {E : Triad K} {S : Frame K}
  {a u A B Q C y H J x z : K}

def tiltSquare (S : Frame K) (u A B : K) := (u*A)^2*B/(S.O*S.h^2)

theorem Bundle.direction (h : Bundle U E S a u A B Q C y H J)
    (hx : Jets U S x z) {t : K} (ht : t^2*(1+tiltSquare S u A B) = 1) :
    A ≠ 0 ∧ Fixed U S.T (axis E y (offset S u A B)) := by
  apply h.fixed (t := t) hx
  rw [h.square]
  exact ht

end Shear
end Moving
end Heat.Flows
