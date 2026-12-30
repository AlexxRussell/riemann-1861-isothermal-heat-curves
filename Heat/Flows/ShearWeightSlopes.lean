module

public import Heat.Flows.ShearWeightSimple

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


namespace Exceptional
namespace Step
variable {S : Frame K} {P : Table K} {a b c : Slice K}
  (h : Step S P a b)
include h

lemma cross_slope (k : Step S P b c) (hl : P.l ≠ 0) :
    (P.l*P.Y-W S P.o (-1) P.l)*D S a.a = (P.l*P.Z-D S P.z)*a.b := by
  have hi := k.slope_law hl
  rw [h.slope] at hi
  have hw : W S P.o 1 (P.z*a.b-P.l*D S a.a) =
      D S P.z*a.b+P.z*W S P.o 1 a.b-
        (W S P.o (-1) P.l*D S a.a+P.l*W S P.o 2 (D S a.a)) := by
    simp only [W,map_sub,Derivation.leibniz,smul_eq_mul]
    push_cast
    ring
  rw [hw,h.slope_law hl,h.intercept_law hl] at hi
  linear_combination hi

lemma cross_intercept (k : Step S P b c) (hl : P.l ≠ 0) :
    (P.Z*P.l)*D S a.a =
      (P.Z*P.z-W S P.o 1 (W S P.o (-1) P.t+P.t*P.Y)-
       (W S P.o (-1) P.t+P.t*P.Y)*P.Y)*a.b := by
  have hi := k.intercept_law hl
  rw [h.weighted_law hl,h.slope,show (2 : ℤ) = 1+1 by decide,W.product,h.slope_law hl] at hi
  linear_combination hi

end Step

end Exceptional
end Shear
end Moving
end Heat.Flows
