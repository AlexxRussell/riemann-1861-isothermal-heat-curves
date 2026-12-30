module

public import Heat.Flows.ShearBalancePotential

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
lemma curvature_sum : G S x = P.gsum S x := by
  rw [h.toHyp.gauss,split,h.dv,h.ev,h.v,h.velocity,h.potential]
  simp only [Table.jsum,Table.gsum,Table.j₂,Table.j₃,Table.j₄,Table.j₅,Table.j₆,Table.j₇,Table.j₈,
    Table.g₂,Table.g₃,Table.g₄,Table.g₅,Table.g₆,Table.g₇,Table.g₈,W]
  push_cast
  ring

lemma normal {c : K} (hc : Coeff S c) (i : ℕ) :
    N S x (c*x^i) = (x^4*D S c+i*u S x*c)*x^i := by
  rw [split,Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.toHyp.power_D,
    Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.toHyp.power_E,hc.fixed]
  ring

end System

end Exceptional
end Shear
end Moving
end Heat.Flows
