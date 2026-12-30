module

public import Heat.Flows.ShearBalanceCompare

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

lemma e4 :
    2*P.l^2*P.m+8*P.l*P.t = 0 := by
  have he := h.residual.1
  simp only [Table.r4,Table.g₃,Table.j₃,Table.g₂,Table.j₂] at he
  linear_combination -he

lemma e5 :
    3*P.d*P.l^2-3*P.l^2*P.n-3*P.l*P.m^2-12*P.l*P.z-12*P.m*P.t = 0 := by
  have he := h.residual.2.1
  simp only [Table.r5,Table.g₄,Table.g₃,Table.j₃,Table.g₂,Table.j₂] at he
  linear_combination 2*he

end System

end Exceptional
end Shear
end Moving
end Heat.Flows
