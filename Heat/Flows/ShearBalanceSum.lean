module

public import Heat.Flows.ShearBalanceFixed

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

set_option maxHeartbeats 3500000 in
lemma sum :
    P.r3+P.r4*x+P.r5*x^2+P.r6 S*x^3+P.r7 S*x^4+
      P.r8 S*x^5+P.r9 S*x^6+P.r10 S*x^7+P.r11 S*x^8+P.r12 S*x^9 = 0 := by
  have hi := h.toHyp.compatibility
  rw [h.curvature_sum,h.potential,h.eu,h.v] at hi
  simp only [Table.gsum,Table.jsum,map_add,
    h.normal h.cg₂,h.normal h.cg₃,h.normal h.cg₄,h.normal h.cg₅,h.normal h.cg₆,h.normal h.cg₇,h.normal h.cg₈,
    h.normal h.cj₂,h.normal h.cj₃,h.normal h.cj₄,h.normal h.cj₅,h.normal h.cj₆,h.normal h.cj₇,h.normal h.cj₈] at hi
  rw [h.velocity] at hi
  push_cast at hi
  simp only [Table.r3,Table.r4,Table.r5,Table.r6,Table.r7,Table.r8,
    Table.r9,Table.r10,Table.r11,Table.r12,W,map_sub]
  push_cast
  apply mul_left_cancel₀ (pow_ne_zero 3 h.toHyp.nz)
  linear_combination hi

end System

end Exceptional
end Shear
end Moving
end Heat.Flows
