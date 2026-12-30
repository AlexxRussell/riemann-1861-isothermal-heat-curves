module

public import Heat.Flows.ShearNormalizeMetric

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
  [CharZero K] (h : Chain S x P a b c d)
include h

theorem impossible : False := by
  by_cases hl : P.l = 0
  · exact h.exclude hl
  · exact (h.leading hl).exclude

end Chain

namespace Hyp
variable {S : Frame K} {x : K} [CharZero K] (h : Hyp S x)
include h

theorem impossible {y z w t : K} (hy : Solution S x y z)
    (hz : Solution S x z w) (hw : Solution S x w t)
    (hi : S.R y*S.D z ≠ S.R z*S.D y) : False := by
  obtain ⟨_,_,_,_,_,k⟩ := h.chain hy hz hw hi
  exact k.impossible

end Hyp

end Exceptional
end Shear
end Moving
end Heat.Flows
