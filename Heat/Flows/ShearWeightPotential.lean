module

public import Heat.Flows.ShearWeightTable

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

lemma cd : Coeff S P.d := by rw [h.drift]; exact h.toHyp.cp.add h.cn

lemma v : Exceptional.v S x = -3*P.l*x-2*P.m*x^2+(P.d-2*P.n)*x^3 := by
  rw [h.drift,h.toHyp.vprofile h.toProfile]

omit [CharZero K] in
lemma force : pot S x = x^3*(P.poly x+P.o*x*(Exceptional.v S x+4*u S x)-
    (P.o^2-D S P.o)*x^5) := by rw [←h.formula,h.toHyp.drive_eq]

lemma action {a b : Slice K} (ha : a.Fixed S)
    (hs : Solution S x (a.eval x) (b.eval x)) :
    (b.a-P.t*a.b)+(b.b-(P.z*a.b-P.l*D S a.a))*x+
      (P.i*a.b-P.l*W S P.o 1 a.b)*x^2+
      (P.j*a.b-(P.d*D S a.a+2*P.m*W S P.o 1 a.b))*x^3+
      (P.k*a.b-(W S P.o 2 (D S a.a)+(P.d+2*P.n)*W S P.o 1 a.b))*x^4+
      (P.L*a.b-W S P.o 3 (W S P.o 1 a.b))*x^5 = 0 := by
  have hi := h.toHyp.action h.toProfile ha hs
  rw [Slice.eval,h.formula,Table.poly,←h.drift] at hi
  linear_combination hi

end System

end Exceptional
end Shear
end Moving
end Heat.Flows
