module

public import Heat.Flows.ShearBalanceTransverse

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

set_option maxHeartbeats 900000 in
lemma potential : J S x = P.jsum S x := by
  have hi := h.force
  rw [pot,split,h.du,h.eu,h.v,h.velocity] at hi
  simp only [Table.jsum,Table.j₂,Table.j₃,Table.j₄,Table.j₅,Table.j₆,Table.j₇,Table.j₈,W]
  rw [Table.poly] at hi
  push_cast
  linear_combination -hi

end System

end Exceptional
end Shear
end Moving
end Heat.Flows
