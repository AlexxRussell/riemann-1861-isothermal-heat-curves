module

public import Heat.Flows.ShearScalingTransverse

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

lemma kappa : (P).κ = w*(E S S.A/2+S.A) := by
  change (E S (w*S.A)+(2-α)*(w*S.A))/2 = _
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.ew]
  ring

omit [CharZero K] in
lemma prod (a : K) : E S (w*a) = α*w*a+w*E S a := by
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.ew]
  ring

omit [CharZero K] in
lemma lprod (a : K) : Geometry.side S (w*a) = w*Geometry.side S a := by
  simp only [lateral,Derivation.leibniz,smul_eq_mul,h.tw]
  ring

lemma hz : (P).H (P).z = ((P).δ-2*(P).a)*(P).z := by
  change w*S.R (w^2*S.O*S.h^2*S.z/4) =
    (2*r+w*S.A-2*(w*S.x))*(w^2*S.O*S.h^2*S.z/4)
  rw [Derivation.leibniz_div_const _ _ _ (d_four _),smul_eq_mul]
  simp only [Derivation.leibniz,smul_eq_mul,d_sq,h.rw,h.ro,h.flat,h.toData.rz]
  ring

end Gauge

end Geometry
end Exceptional
end Shear
end Moving
end Heat.Flows
