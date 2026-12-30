module

public import Heat.Flows.ShearWeightSlopes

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
namespace Chain
variable {S : Frame K} {x : K} {P : Table K} {a b c d : Slice K}
  (h : Chain S x P a b c d)
include h

lemma parallel (hl : P.l ≠ 0) : D S a.b*b.b = D S b.b*a.b := by
  have ha := h.ab.slope_law hl
  have hb := h.bc.slope_law hl
  unfold W at ha hb
  linear_combination b.b*ha-a.b*hb

lemma Z (hl : P.l ≠ 0) : P.Z = 0 :=
  (mul_eq_zero.mp (h.compare (h.parallel hl) (h.ab.cross_intercept h.bc hl)
    (h.bc.cross_intercept h.cd' hl)).1).resolve_right hl

lemma rate (hl : P.l ≠ 0) : W S P.o (-1) P.l = P.l*P.Y :=
  (sub_eq_zero.mp (h.compare (h.parallel hl) (h.ab.cross_slope h.bc hl)
    (h.bc.cross_slope h.cd' hl)).1).symm

lemma steady (hl : P.l ≠ 0) : D S P.z = 0 := by
  have hi := (h.compare (h.parallel hl) (h.ab.cross_slope h.bc hl)
    (h.bc.cross_slope h.cd' hl)).2
  rwa [h.Z hl,mul_zero,zero_sub,neg_eq_zero] at hi

end Chain

end Exceptional
end Shear
end Moving
end Heat.Flows
