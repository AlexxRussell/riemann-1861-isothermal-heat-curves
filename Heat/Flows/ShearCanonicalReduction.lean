module

public import Heat.Flows.ShearCanonicalField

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

namespace Geometry
namespace Leading
variable {P : Model K} {s : K} [CharZero K] (h : Leading P s)
include h

lemma gap_ne : Obstruction.gap s P.z ≠ 0 := by
  rw [h.gap]
  exact mul_ne_zero (by norm_num) h.toLaws.ln

lemma shear_ne : 32*P.a^2-8*Obstruction.gap s P.z ≠ 0 := by
  rw [h.gap,←h.shape,show 32*P.a^2-8*(4*(P.a^2+P.b^2)) = -32*P.b^2 by ring]
  exact mul_ne_zero (by norm_num) (pow_ne_zero 2 h.toLaws.bn)

end Leading

end Geometry
end Exceptional
end Shear
end Moving
end Heat.Flows
