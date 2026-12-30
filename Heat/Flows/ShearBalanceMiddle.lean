module

public import Heat.Flows.ShearBalanceLow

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

lemma e6 :
    9*P.d*P.l*P.m+6*P.d*P.t+8*P.i*P.l+2*P.l*W S P.o (-1) P.l-
    5*P.l*P.m*P.n-8*P.m*P.z-14*P.n*P.t = 0 := by
  have he := h.residual.2.2.1
  have h₃ : D S 3 = 0 := by simpa using (D S).map_natCast 3
  simp only [Table.r6,Table.g₅,Table.j₅,Table.g₄,Table.g₃,Table.j₃,Table.g₂,Table.j₂,W,
    map_sub,Derivation.leibniz,smul_eq_mul,Derivation.leibniz_div,map_neg,d_sq,d_four,h₃] at he
  unfold W
  push_cast at he ⊢
  linear_combination 2*he

lemma e7 :
    6*P.d*P.l*P.n+3*P.d*P.m^2+6*P.d*P.z+4*P.i*P.m+4*P.j*P.l+3*P.l*D S P.m-
    2*P.l*P.n^2+2*W S P.o (-1) P.l*P.m-10*P.n*P.z+4*W S P.o (-1) P.t = 0 := by
  have he := h.residual.2.2.2.1
  simp only [Table.r7,Table.g₆,Table.j₆,Table.g₅,Table.j₅,Table.g₄,Table.j₄,Table.g₃,Table.j₃,W,
    map_sub,map_add,Derivation.leibniz,smul_eq_mul,Derivation.leibniz_div,map_neg,d_four,d_two] at he
  unfold W
  push_cast at he ⊢
  linear_combination 2*he

end System

end Exceptional
end Shear
end Moving
end Heat.Flows
