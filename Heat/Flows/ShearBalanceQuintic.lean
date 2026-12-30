module

public import Heat.Flows.ShearBalanceMiddle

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

lemma e8 :
    -3*P.d^2*P.m-6*P.d*P.i-2*P.d*W S P.o (-1) P.l+3*P.d*P.m*P.n+
    W S P.o 1 P.d*P.l+6*P.i*P.n-P.l*W S P.o 1 P.n+2*W S P.o (-1) P.l*P.n+4*D S P.z = 0 := by
  have he := h.residual.2.2.2.2
  have h₃ : D S 3 = 0 := by simpa using (D S).map_natCast 3
  simp only [Table.r8,Table.g₇,Table.j₇,Table.g₆,Table.j₆,Table.g₅,Table.j₅,Table.g₄,Table.j₄,W,
    map_sub,map_add,Derivation.leibniz,smul_eq_mul,Derivation.leibniz_div,map_neg,d_sq,d_two,h₃] at he
  unfold W
  push_cast at he ⊢
  linear_combination 2*he

end System

end Exceptional
end Shear
end Moving
end Heat.Flows
