module

public import Heat.Flows.ProportionConstantLaw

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


namespace Proportion
namespace Model
variable (P : Model K)

/-- Signed Jacobian of two first integrals in the commuting frame. -/
def J (x z : K) := P.δ z*P.D x-P.δ x*P.D z

/-- Eliminate the common first-order term and the second horizontal
derivatives. -/
def wedge (x z : K) (f : K → K) := P.δ z*f x-P.δ x*f z

end Model

namespace Gauge
variable {S : Frame K} {a u c n v : K} [CharZero K] (h : Gauge S a u c n v)
include h

local notation "M" => (normalize S a u c n v)

omit [CharZero K] in
lemma independent {x z : K} (he : S.R x*S.D z ≠ S.R z*S.D x) : (M).J x z ≠ 0 := by
  have hw := h.w_ne
  have hn := h.nn
  have hh := h.h_ne
  have hj : (M).J x z = (n*w S c/S.h)*n*(S.R x*S.D z-S.R z*S.D x) := by
    rw [Model.J,Model.horizontal,Model.horizontal]
    change (n*w S c/S.h*S.D z)*(n*S.R x+(-(M).l)*(n*w S c/S.h*S.D x))-
      (n*w S c/S.h*S.D x)*(n*S.R z+(-(M).l)*(n*w S c/S.h*S.D z)) = _
    ring
  rw [hj]
  exact mul_ne_zero (mul_ne_zero (div_ne_zero (mul_ne_zero hn hw) hh) hn) (sub_ne_zero.mpr he)

lemma line {x : K} (hx : S.T x = 0) (hd : (M).δ ((M).δ x) = 0) :
    (M).δ ((M).δ ((M).D x)) = 0 := by
  rw [h.commute _ hx,h.commute _ (h.tδ hx),hd,map_zero]

end Gauge

end Proportion
end Shear
end Moving
end Heat.Flows
