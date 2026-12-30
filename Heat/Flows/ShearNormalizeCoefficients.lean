module

public import Heat.Flows.ShearNormalizeGauge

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

lemma g : (Y).g = 3*(P.s x-1)/4 := by
  apply mul_left_cancel₀ (pow_ne_zero 2 h.nx)
  have he : (P.l*x)^2*(Y).g = G S x := by
    change (P.l*x)^2*((P.w x)^2*S.L) = x^8*S.L
    rw [←mul_assoc,←mul_pow,h.weights]; ring
  rw [he,h.gauss,Table.s]
  have hn := h.hl
  field_simp
  ring

lemma j : (Y).j = -3+15*P.s x/4-(P.s x)^2 := by
  apply mul_left_cancel₀ (pow_ne_zero 2 h.nx)
  have he : (P.l*x)^2*(Y).j = J S x := by
    change (P.l*x)^2*((P.w x)^2*S.B*S.P/2) = x^4*S.h*S.P/2
    rw [←mul_div_assoc,←mul_assoc,←mul_assoc,←mul_pow,h.weights,Frame.B]
    linear_combination (x^4*S.h*S.P/2)*h.toSystem.toHyp.root
  rw [he,h.potential,Table.s]
  have hn := h.hl
  field_simp
  ring

end Leading

end Exceptional
end Shear
end Moving
end Heat.Flows
