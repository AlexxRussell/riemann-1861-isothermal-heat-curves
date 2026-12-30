module

public import Heat.Flows.ShearWeightRatios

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

lemma leading_j (hl : P.l ≠ 0) : P.j = 2*P.m*P.Y := by
  apply h.cancel
  · rw [h.ab.second,h.ab.slope_law hl,h.zero_drift (h.parallel hl),zero_mul,zero_add]
    ring
  · rw [h.bc.second,h.bc.slope_law hl,h.zero_drift (h.parallel hl),zero_mul,zero_add]
    ring

lemma leading_k (hl : P.l ≠ 0) : P.k = 2*P.n*P.Y := by
  have hz := h.Z hl
  rw [Table.Z,h.zero_drift (h.parallel hl),zero_add] at hz
  exact sub_eq_zero.mp hz

lemma leading_L (hl : P.l ≠ 0) : P.L = W S P.o 2 P.Y+P.Y^2 :=
  h.cancel (h.ab.curvature_law hl) (h.bc.curvature_law hl)

omit h in
lemma leading_i (hl : P.l ≠ 0) : P.i = P.l*P.Y := by
  rw [Table.Y]
  field_simp

end Chain

end Exceptional
end Shear
end Moving
end Heat.Flows
