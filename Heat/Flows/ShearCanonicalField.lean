module

public import Heat.Flows.ShearCanonicalShape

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

lemma field : Obstruction.Flow ((16*P.L) • P.H) s P.z P.a P.y := by
  constructor
  · change 16*P.L*P.H s = _
    rw [h.hs,h.gap]
    ring
  · change 16*P.L*P.H P.z = _
    rw [h.hz',h.gap]
    ring
  · change 16*P.L*P.H P.a = _
    rw [←h.normal,h.gap]
    ring
  · exact h.slope

end Leading

end Geometry
end Exceptional
end Shear
end Moving
end Heat.Flows
