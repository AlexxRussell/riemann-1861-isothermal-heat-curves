module

public import Heat.Flows.EulerFormFixed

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
namespace Expansion
variable {S : Frame K} {x a b A B c d f g i : K} [CharZero K]
  (H : Expansion S x a b A B c d f g i)
include H

lemma bounded (h : Hyp S x) (k : Measured S x) :
    ∃ y, Bound S x 3 y ∧ u S x = x*y := by
  by_cases hb : b = 0
  · exact H.plain h k hb
  by_cases ha : a = 0
  · exact H.simple h k ha hb
  apply h.remove_initial k
  apply H.double h k (H.ca.neg.div H.cb) (div_ne_zero (neg_ne_zero.mpr ha) hb) hb
  field_simp
  ring

end Expansion

end Exceptional
end Shear
end Moving
end Heat.Flows
