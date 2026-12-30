module

public import Heat.Flows.ShearMinimalRelation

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

lemma conserved : P.b^2*P.energy = P.L*P.w^2 := by
  have he := h.toLaws.U
  rw [h.U] at he
  linear_combination -P.b^2*h.norm+4*(P.b*P.d+P.a*P.w/2)*he+P.w^2*h.shape

lemma energy_rate :
    P.L*P.H P.energy = 2*P.a*P.z*(P.energy-P.L*P.rate) := by
  have hi : P.H P.energy = 2*P.z*P.H P.w+(P.rate+2*P.w)*P.H P.z := by
    rw [Model.energy]
    simp only [map_add,Derivation.leibniz,smul_eq_mul,d_sq,d_two,h.hg,h.rate]
    ring
  rw [hi,h.hz']
  linear_combination 2*P.z*h.hw

end Minimal

end Geometry
end Exceptional
end Shear
end Moving
end Heat.Flows
