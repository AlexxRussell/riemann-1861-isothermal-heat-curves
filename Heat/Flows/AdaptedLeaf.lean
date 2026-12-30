module

public import Heat.Flows.AdaptedFields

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

variable [CharZero K]

namespace Bundle
variable {U : Space K} {E : Triad K} {S : Frame K}
  {a u A B Q C y H J : K} (h : Bundle U E S a u A B Q C y H J)
include h

lemma leaf : Adapted (adapted U E S a u A B Q C y H J) := by
  have f := h.tilt.frame
  have k := h.tilt.roots
  have m := f.basic
  refine ⟨h.scaled.ortho,h.first,h.middle,h.third,div_ne_zero h.h_ne h.nz,
    h.tilt.nz,mt h.fibre_iff.mp (show S.T y ≠ 0 from ?_),
    ?_,?_,?_,?_,?_,?_,?_,?_,h.stableR,h.stableD⟩
  · rw [h.tilt.vertical_deriv]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero k.scale k.slope) h.tilt.width) (f.avoid k.zero)
  all_goals
    rw [h.fibre_iff]
    simp [adapted,Derivation.leibniz_div,Derivation.leibniz,d_two,h.th,h.tj,m.th,m.tQ,m.tA,
      f.base,f.slope,k.left,k.right,f.y_basic.1,h.tilt.constant]

end Bundle

end Shear
end Moving
end Heat.Flows
