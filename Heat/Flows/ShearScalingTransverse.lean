module

public import Heat.Flows.ShearScalingCoefficients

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

lemma c :
    2*(P).c = (2*α-2)*(P).z+w^2*S.B*S.z*(S.Q-S.Y) := by
  rw [←(P).ez]
  change E S (w^2*S.O*S.h^2*S.z/4) =
    (2*α-2)*(w^2*S.O*S.h^2*S.z/4)+w^2*S.B*S.z*(S.Q-S.Y)
  rw [Derivation.leibniz_div_const _ _ _ (d_four _),smul_eq_mul]
  simp only [Derivation.leibniz,smul_eq_mul,d_sq,h.ew,h.eo,h.eh,Frame.B]
  rw [e _ S.z,h.basic.dz]
  have hn := h.toHyp.hh
  field_simp
  ring

lemma d : 2*(P).d = -w^2*S.B*S.z*S.V := by
  rw [←(P).tz]
  change side S (w^2*S.O*S.h^2*S.z/4) = _
  rw [lateral,Derivation.leibniz_div_const _ _ _ (d_four _),smul_eq_mul]
  simp only [Derivation.leibniz,smul_eq_mul,d_sq,h.tw,h.basic.tO,h.basic.th,h.basic.tz,Frame.B]
  have hn := h.toHyp.hh
  field_simp
  ring

lemma M : (P).M = (α-2)*(P).z+w^2*S.B*S.z*(S.F-S.Y) := by
  rw [Model.M,show (P).α = α from rfl,show (P).j = w^2*S.B*S.P/2 from rfl]
  linear_combination h.c-w^2*S.B*h.basic.zF

end Gauge

end Geometry
end Exceptional
end Shear
end Moving
end Heat.Flows
