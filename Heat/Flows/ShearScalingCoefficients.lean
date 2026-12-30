module

public import Heat.Flows.ShearScalingFrame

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

lemma zn : (P).z ≠ 0 := by
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ h.nw)
    h.toHyp.oh) (pow_ne_zero _ h.toHyp.hh)) h.basic.nz) (by norm_num)

omit [CharZero K] in
lemma eo : E S S.O = -4*S.O := by
  rw [e,h.side]
  have hn := h.toHyp.hh
  field_simp
  ring

lemma eh : E S S.h = 2*S.Q+S.h := by
  rw [e,h.toHyp.dh]
  have hn := h.toHyp.hh
  field_simp

omit [CharZero K] in
lemma tg : (P).T (P).g = 0 := by
  change side S (w^2*S.L) = 0
  simp [lateral,Derivation.leibniz,h.tw,h.basic.tL]

lemma changing : (P).T (P).z ≠ 0 := by
  change side S (w^2*S.O*S.h^2*S.z/4) ≠ 0
  rw [lateral,Derivation.leibniz_div_const _ _ _ (d_four _),smul_eq_mul]
  simp only [Derivation.leibniz,smul_eq_mul,d_sq,h.tw,h.basic.tO,h.basic.th,
    mul_zero,add_zero]
  exact mul_ne_zero (div_ne_zero (neg_ne_zero.mpr two_ne_zero) h.toHyp.hh)
    (mul_ne_zero (inv_ne_zero (by norm_num)) (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (pow_ne_zero _ h.nw) h.toHyp.oh) (pow_ne_zero _ h.toHyp.hh))
      h.basic.varying))

end Gauge

end Geometry
end Exceptional
end Shear
end Moving
end Heat.Flows
