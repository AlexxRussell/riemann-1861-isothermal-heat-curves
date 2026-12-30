module

public import Heat.Flows.ShearGeometryIndependent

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
namespace Laws
variable {P : Model K} [CharZero K] (h : Laws P)
include h

lemma radial :
    P.H P.R = P.H P.a*P.c+P.a*P.H P.c+
      (P.r+P.δ-2*P.v+2*P.a)*P.U+2*P.d^2-P.z*P.b*P.T P.a := by
  have he := congrArg P.H h.inner
  simp only [map_add,Derivation.leibniz,smul_eq_mul,h.hb,h.hd] at he
  rw [←h.U]
  linear_combination -he

lemma transverse :
    2*P.d^2 = P.H P.R-P.H P.a*P.c-
      P.a*((P.δ-2*P.a-P.v)*P.c-P.α*P.H P.z/2-2*P.U)-
      (P.r+P.δ-2*P.v+2*P.a)*P.U+
      P.z*(P.E P.g/2-P.c)-P.M*P.b^2+2*P.a*P.U := by
  have he := h.hc
  rw [mul_assoc 2 P.b,h.U] at he
  linear_combination -h.radial-P.a*he+h.mixed

end Laws

end Geometry
end Exceptional
end Shear
end Moving
end Heat.Flows
