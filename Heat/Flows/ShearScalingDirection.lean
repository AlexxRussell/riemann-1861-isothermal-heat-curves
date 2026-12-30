module

public import Heat.Flows.ShearScalingBrackets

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

lemma cod_second :
    (P).z*((P).E (P).b-(P).T (P).a) = (P).M*(P).b-2*(P).a*(P).d := by
  rw [h.M,mul_right_comm 2 (P).a (P).d,h.d]
  change (w^2*S.O*S.h^2*S.z/4)*(E S (w*S.β)-Geometry.side S (w*S.x)) =
    ((α-2)*(w^2*S.O*S.h^2*S.z/4)+w^2*S.B*S.z*(S.F-S.Y))*(w*S.β)-
      (-w^2*S.B*S.z*S.V)*(w*S.x)
  rw [h.prod,h.lprod,e,lateral,h.db,Frame.B]
  have hn := h.toHyp.hh
  field_simp
  ring

end Gauge

end Geometry
end Exceptional
end Shear
end Moving
end Heat.Flows
