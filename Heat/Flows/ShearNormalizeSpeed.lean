module

public import Heat.Flows.ShearNormalizeDerivative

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
namespace Leading
variable {S : Frame K} {x : K} {P : Table K} [CharZero K] (h : Leading S x P)
include h

local notation "Y" => (Geometry.scale S (P.w x) 3 (1-P.s x))

lemma ew : E S (P.w x) = 3*P.w x := by
  rw [Table.w,Derivation.leibniz_div_const _ _ _ h.cl.fixed,
    smul_eq_mul,h.toSystem.toHyp.power_E]
  push_cast
  ring

lemma tw : S.T (P.w x) = 0 := by
  simp [Table.w,Derivation.leibniz_div,Derivation.leibniz_pow,h.cl.basic,
    h.toSystem.toHyp.tx]

lemma rw' : S.R (P.w x) = (3*q S-P.o)*P.w x := by
  have he : S.R (x^3) = 3*q S*x^3 := by
    rw [pow_succ,Derivation.leibniz,smul_eq_mul,smul_eq_mul,d_sq,h.toSystem.toHyp.rx]
    ring
  rw [Table.w,Derivation.leibniz_div,smul_eq_mul,smul_eq_mul,smul_eq_mul,he,h.rl]
  have hn := h.hl
  field_simp

end Leading

end Exceptional
end Shear
end Moving
end Heat.Flows
