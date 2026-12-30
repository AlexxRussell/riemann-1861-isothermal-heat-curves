module

public import Heat.Flows.ShearWeightLinear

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
namespace Table
variable (P : Table K)

def Y := P.i/P.l
def Z := P.k-(P.d+2*P.n)*P.Y

end Table

namespace Step
variable {S : Frame K} {P : Table K} {a b : Slice K}
  (h : Step S P a b)
include h

lemma slope_law (hl : P.l ≠ 0) : W S P.o 1 a.b = P.Y*a.b := by
  rw [Table.Y,div_mul_eq_mul_div,eq_div_iff hl,mul_comm,←h.first]

lemma intercept_law (hl : P.l ≠ 0) : W S P.o 2 (D S a.a) = P.Z*a.b := by
  have he := h.third
  rw [h.slope_law hl] at he
  rw [Table.Z]
  linear_combination -he

lemma weighted_law (hl : P.l ≠ 0) :
    D S b.a = (W S P.o (-1) P.t+P.t*P.Y)*a.b := by
  have hi := h.slope_law hl
  rw [h.intercept,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  unfold W at *
  push_cast at hi ⊢
  linear_combination P.t*hi

lemma curvature_law (hl : P.l ≠ 0) :
    P.L*a.b = (W S P.o 2 P.Y+P.Y^2)*a.b := by
  rw [h.fourth,h.slope_law hl,show (3 : ℤ) = 2+1 by decide,
    W.product,h.slope_law hl]
  ring

end Step

end Exceptional
end Shear
end Moving
end Heat.Flows
