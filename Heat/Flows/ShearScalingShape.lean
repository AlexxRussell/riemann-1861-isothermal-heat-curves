module

public import Heat.Flows.ShearScalingTangent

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

lemma shape : (P).a^2+(P).b^2 = (P).L := by
  have hi := h.toData.shape
  rw [h.toHyp.M,Frame.B] at hi
  change (w*S.x)^2+(w*S.β)^2 = w^2*S.L-w^2*S.O*S.h^2*S.z/4
  linear_combination w^2*hi

lemma hb : (P).H (P).b = ((P).r-(P).v+2*(P).a)*(P).b+2*(P).d := by
  rw [h.d]
  change w*S.R (w*S.β) = (r-w*S.A+2*(w*S.x))*(w*S.β)+_
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.rw,h.toData.rb]
  ring

lemma ha : (P).H (P).a =
    2*(P).a^2-2*(P).g+(3-2*(P).α)*(P).z+((P).r-(P).v)*(P).a+(P).j+2*(P).c := by
  rw [h.c]
  change w*S.R (w*S.x) =
    2*(w*S.x)^2-2*(w^2*S.L)+(3-2*α)*(w^2*S.O*S.h^2*S.z/4)+
      (r-w*S.A)*(w*S.x)+w^2*S.B*S.P/2+
        ((2*α-2)*(w^2*S.O*S.h^2*S.z/4)+w^2*S.B*S.z*(S.Q-S.Y))
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.rw,h.toData.rx,h.toHyp.M,Frame.B]
  ring

end Gauge

end Geometry
end Exceptional
end Shear
end Moving
end Heat.Flows
