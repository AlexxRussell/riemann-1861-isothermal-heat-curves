module

public import Heat.Flows.ShearBalanceLeading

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

lemma potential :
    J S x = -3*P.l^2*x^2-15*P.l*P.m*x^3/4-P.m^2*x^4 := by
  obtain ⟨hz,hi,hj,hk,hL⟩ := h.tail
  rw [h.toSystem.potential,Table.jsum,Table.j₂,Table.j₃,Table.j₄,
    Table.j₅,Table.j₆,Table.j₇,Table.j₈,h.hd,h.t,h.steady,h.m,h.vanishing,hz,hi,hj,hk,hL,
    show W S P.o 1 0 = 0 by simp [W]]
  ring

lemma gauss : G S x = -3*P.l*x^2*(P.l+P.m*x)/4 := by
  obtain ⟨hz,hi,hj,hk,hL⟩ := h.tail
  rw [h.toSystem.curvature_sum,Table.gsum,Table.g₂,Table.g₃,Table.g₄,
    Table.g₅,Table.g₆,Table.g₇,Table.g₈,h.hd,h.t,h.steady,h.vanishing,hz,hi,hj,hk,hL,
    show W S P.o 1 0 = 0 by simp [W]]
  ring

end Leading

end Exceptional
end Shear
end Moving
end Heat.Flows
