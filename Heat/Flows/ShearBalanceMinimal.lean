module

public import Heat.Flows.ShearBalanceQuintic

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
namespace Chain
variable {S : Frame K} {x : K} {P : Table K} {a b c d : Slice K}
  [CharZero K] (h : Chain S x P a b c d)
include h

lemma no_second (hl : P.l = 0) : P.m = 0 := by
  by_contra hm
  have he := h.toSystem.e5
  rw [hl] at he
  have ht : P.t = 0 := by
    apply mul_left_cancel₀ hm
    linear_combination -he/12
  have hf := h.toSystem.e6
  rw [hl,ht] at hf
  apply h.nontrivial hl ht
  apply mul_left_cancel₀ hm
  linear_combination -hf/8

lemma constant (hl : P.l = 0) : D S P.z = 0 := by
  have he := h.toSystem.e8
  rw [h.zero_i hl,h.no_second hl,hl,show W S P.o (-1) 0 = 0 by simp [W]] at he
  linear_combination he/4

lemma no_third (hl : P.l = 0) : P.n = 0 := by
  by_contra hn
  have hd := h.flat hl (h.constant hl)
  have he := h.toSystem.e6
  rw [h.no_second hl,hl,hd] at he
  have ht : P.t = 0 := by
    apply mul_left_cancel₀ hn
    linear_combination -he/14
  have hf := h.toSystem.e7
  rw [h.no_second hl,hl,hd,ht,show W S P.o (-1) 0 = 0 by simp [W]] at hf
  apply h.nontrivial hl ht
  apply mul_left_cancel₀ hn
  linear_combination -hf/10

theorem minimal (hl : P.l = 0) : S.A = 0 := by
  have hi := h.toSystem.v
  rw [hl,h.no_second hl,h.no_third hl,h.flat hl (h.constant hl)] at hi
  apply mul_left_cancel₀ (pow_ne_zero 4 h.toSystem.toHyp.nz)
  unfold v at hi
  linear_combination hi

end Chain

end Exceptional
end Shear
end Moving
end Heat.Flows
