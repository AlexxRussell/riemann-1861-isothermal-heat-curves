module

public import Heat.Flows.ShearWeightLeading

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

lemma zero_i (hl : P.l = 0) : P.i = 0 := by
  apply h.cancel
  · rw [h.ab.first,hl,zero_mul,zero_mul]
  · rw [h.bc.first,hl,zero_mul,zero_mul]

lemma nontrivial (hl : P.l = 0) (ht : P.t = 0) : P.z ≠ 0 := by
  intro hz
  have hi := h.ab.slope
  have hj := h.ab.intercept
  rw [hl,hz,zero_mul,zero_mul,sub_zero] at hi
  rw [ht,zero_mul] at hj
  exact h.rank (by rw [hi,hj,map_zero]; ring)

lemma flat (hl : P.l = 0) (hz : D S P.z = 0) : P.d = 0 := by
  apply h.zero_drift
  rw [h.ab.slope,hl,zero_mul,sub_zero,Derivation.leibniz,smul_eq_mul,smul_eq_mul,hz]
  ring

end Chain

end Exceptional
end Shear
end Moving
end Heat.Flows
