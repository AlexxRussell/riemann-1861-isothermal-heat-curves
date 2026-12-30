module

public import Heat.Flows.ShearBalanceMixed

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

lemma relation : P.Y*P.n = 0 := by
  have he := h.toSystem.e8
  rw [h.hd,h.hr,h.hi,h.hz,show W S P.o 1 0 = 0 by simp [W]] at he
  apply mul_left_cancel₀ h.hl
  linear_combination (he+P.l*h.derivative)/9

lemma fixed : P.Y = 0 := by
  rcases mul_eq_zero.mp h.relation with he|he
  · exact he
  · have hi := h.Y
    rw [he] at hi
    apply mul_left_cancel₀ h.hl
    linear_combination hi/20

lemma steady : W S P.o (-1) P.l = 0 := by rw [h.hr,h.fixed,mul_zero]

lemma vanishing : P.n = 0 := by
  by_contra hn
  have hm : P.m = 0 := by
    have hi := h.Y
    rw [h.fixed] at hi
    apply mul_right_cancel₀ hn
    linear_combination hi
  have he := h.toSystem.e7
  rw [h.hd,h.hj,h.fixed,h.t,h.z,hm,map_zero] at he
  have hz : W S P.o (-1) (-P.l*0/4) = 0 := by simp [W]
  rw [hz] at he
  apply hn
  apply mul_left_cancel₀ h.hl
  apply mul_left_cancel₀ hn
  linear_combination 2*he

end Leading

end Exceptional
end Shear
end Moving
end Heat.Flows
