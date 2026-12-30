module

public import Heat.Flows.ShearMinimalFrame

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

namespace Geometry
namespace Minimal
variable {P : Model K} [CharZero K] (h : Minimal P)
include h

lemma hc' :
    2*P.L*P.H P.c = P.a*(4*P.c*P.g-4*P.g^2-9*P.g*P.z-P.E P.g*P.z+8*P.z^2) := by
  have hi := h.toLaws.tangential
  rw [h.kappa,h.α,h.delta,h.v,h.hz',h.U,Model.w,Model.L] at hi
  rw [Model.L]
  linear_combination 2*hi

lemma hw : P.L*P.H P.w = P.a*(P.energy+2*P.L*P.w) := by
  have hi := h.hc'
  rw [Model.L] at hi
  simp only [Model.energy,Model.rate,Model.w,Model.L,map_add,Derivation.leibniz,
    smul_eq_mul,map_neg,d_two,d_four,h.hg,h.hz']
  linear_combination -hi

lemma hb' : P.H (P.b^2) = 2*P.a*(2*P.b^2+P.w) := by
  have hi := h.toLaws.U
  rw [h.U] at hi
  rw [d_sq,h.hb,h.r,h.v]
  linear_combination 4*hi

end Minimal

end Geometry
end Exceptional
end Shear
end Moving
end Heat.Flows
