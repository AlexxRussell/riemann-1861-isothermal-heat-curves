module

public import Heat.Flows.ShearBalanceResidue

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
namespace System
variable {S : Frame K} {x : K} {P : Table K} [CharZero K] (h : System S x P)
include h

omit [CharZero K] in
lemma cr3 : Coeff S (P.r3) := by
  unfold Table.r3
  repeat' first
    | exact h.cl | exact h.cg₂ | exact h.cj₂
    | apply Coeff.add | apply Coeff.mul | apply Coeff.neg | apply Coeff.num

omit [CharZero K] in
lemma cr4 : Coeff S (P.r4) := by
  unfold Table.r4
  repeat' first
    | exact h.cl | exact h.cg₃ | exact h.cj₃ | exact h.cm | exact h.cg₂ | exact h.cj₂
    | apply Coeff.add | apply Coeff.mul | apply Coeff.neg | apply Coeff.num

lemma cr5 : Coeff S (P.r5) := by
  unfold Table.r5
  repeat' first
    | exact h.cl | exact h.cg₄ | exact h.cm | exact h.cg₃ | exact h.cj₃ | exact h.cd | exact h.cg₂ | exact h.cj₂ | exact h.cn
    | apply Coeff.add | apply Coeff.sub | apply Coeff.mul | apply Coeff.neg | apply Coeff.num

lemma cr6 : Coeff S (P.r6 S) := by
  unfold Table.r6
  repeat' first
    | exact h.cl | exact h.cg₅ | exact h.cj₅ | exact h.cm | exact h.cg₄ | exact h.cd | exact h.cg₃ | exact h.cj₃ | exact h.cn | exact h.cg₂ | exact h.cj₂
    | apply Coeff.weighted h.toHyp h.co | apply Coeff.add | apply Coeff.sub | apply Coeff.mul | apply Coeff.neg | apply Coeff.num

lemma cr7 : Coeff S (P.r7 S) := by
  unfold Table.r7
  repeat' first
    | exact h.cl | exact h.cg₆ | exact h.cj₆ | exact h.cm | exact h.cg₅ | exact h.cj₅ | exact h.cd | exact h.cg₄ | exact h.cj₄ | exact h.cn | exact h.cg₃ | exact h.cj₃
    | apply Coeff.weighted h.toHyp h.co | apply Coeff.add | apply Coeff.sub | apply Coeff.mul | apply Coeff.neg | apply Coeff.num

lemma cr8 : Coeff S (P.r8 S) := by
  unfold Table.r8
  repeat' first
    | exact h.cl | exact h.cg₇ | exact h.cj₇ | exact h.cm | exact h.cg₆ | exact h.cj₆ | exact h.cd | exact h.cg₅ | exact h.cj₅ | exact h.cn | exact h.cg₄ | exact h.cj₄
    | apply Coeff.weighted h.toHyp h.co | apply Coeff.add | apply Coeff.sub | apply Coeff.mul | apply Coeff.neg | apply Coeff.num

lemma cr9 : Coeff S (P.r9 S) := by
  unfold Table.r9
  repeat' first
    | exact h.cl | exact h.cg₈ | exact h.cj₈ | exact h.cm | exact h.cg₇ | exact h.cj₇ | exact h.cd | exact h.cg₆ | exact h.cj₆ | exact h.cn | exact h.cg₅ | exact h.cj₅
    | apply Coeff.weighted h.toHyp h.co | apply Coeff.add | apply Coeff.sub | apply Coeff.mul | apply Coeff.neg | apply Coeff.num

lemma cr10 : Coeff S (P.r10 S) := by
  unfold Table.r10
  repeat' first
    | exact h.cm | exact h.cj₈ | exact h.cd | exact h.cg₇ | exact h.cj₇ | exact h.cn | exact h.cg₆ | exact h.cj₆
    | apply Coeff.weighted h.toHyp h.co | apply Coeff.add | apply Coeff.sub | apply Coeff.mul | apply Coeff.neg | apply Coeff.num

lemma cr11 : Coeff S (P.r11 S) := by
  unfold Table.r11
  repeat' first
    | exact h.cd | exact h.cg₈ | exact h.cj₈ | exact h.cn | exact h.cg₇ | exact h.cj₇
    | apply Coeff.weighted h.toHyp h.co | apply Coeff.add | apply Coeff.sub | apply Coeff.mul | apply Coeff.neg | apply Coeff.num

lemma cr12 : Coeff S (P.r12 S) := by
  unfold Table.r12
  repeat' first
    | exact h.cg₈ | exact h.cj₈
    | apply Coeff.weighted h.toHyp h.co | apply Coeff.sub

end System

end Exceptional
end Shear
end Moving
end Heat.Flows
