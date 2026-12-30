module

public import Heat.Flows.ShearScalingShape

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

omit [CharZero K] in
lemma factor : S.R (-2/S.h) = -S.A*(-2/S.h) := by
  rw [Derivation.leibniz_div,smul_eq_mul,smul_eq_mul,smul_eq_mul,map_neg,d_two,h.flat]
  have hn := h.toHyp.hh
  field_simp
  ring

omit [CharZero K] in
lemma he (y : K) :
    (P).H ((P).E y) = (P).E ((P).H y)-(P).α*(P).H y-(P).v*(P).E y-2*(P).b*(P).T y := by
  change w*S.R (E S y) =
    E S (w*S.R y)-α*(w*S.R y)-(w*S.A)*E S y-2*(w*S.β)*Geometry.side S y
  rw [h.prod,e,e,lateral,Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.factor]
  linear_combination w*(-2/S.h)*h.brackets.rd y

end Gauge

end Geometry
end Exceptional
end Shear
end Moving
end Heat.Flows
