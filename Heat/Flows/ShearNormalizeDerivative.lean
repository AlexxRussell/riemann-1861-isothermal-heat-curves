module

public import Heat.Flows.ShearNormalizeCoordinates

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

lemma rs : S.R (P.s x) = (q S-P.o)*P.s x := by
  rw [Table.s,Derivation.leibniz_div,smul_eq_mul,smul_eq_mul,smul_eq_mul,map_neg,
    Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.rm,h.rl,h.toSystem.toHyp.rx]
  have hn := h.hl
  field_simp
  ring

lemma es : E S (P.s x) = P.s x := by
  rw [Table.s,Derivation.leibniz_div_const _ _ _ h.cl.fixed,smul_eq_mul,map_neg,
    Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.toSystem.toHyp.ex,h.cm.fixed]
  ring

lemma ts : S.T (P.s x) = 0 := by
  simp [Table.s,Derivation.leibniz_div,Derivation.leibniz,h.cl.basic,h.cm.basic,
    h.toSystem.toHyp.tx]

lemma hs : (Y).H (P.s x) = P.s x*(1-P.s x) := by
  rw [Geometry.horizontal,h.rs,←h.rq]
  ring

end Leading

end Exceptional
end Shear
end Moving
end Heat.Flows
