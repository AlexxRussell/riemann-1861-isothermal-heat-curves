module

public import Heat.Flows.ShearScalingCodazzi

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
namespace Gauge
variable {S : Frame K} {x w α r : K} [CharZero K] (h : Gauge S x w α r)
include h

local notation "P" => (scale S w α r)

theorem laws (he : (P).E (P).δ = 0) (ht : (P).T (P).δ = 0) : Laws P :=
  ⟨h.zn,h.changing,h.tg,h.shape,h.hz,h.ha,h.hb,h.he,h.ht,he,ht,h.cod_first,h.cod_second⟩

end Gauge

end Geometry
end Exceptional
end Shear
end Moving
end Heat.Flows
