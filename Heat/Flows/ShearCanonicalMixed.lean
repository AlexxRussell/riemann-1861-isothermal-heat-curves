module

public import Heat.Flows.ShearCanonicalNormal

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
namespace Leading
variable {P : Model K} {s : K} [CharZero K] (h : Leading P s)
include h

lemma R :
    16*P.R = -8*P.a*(P.j-6*P.z)+15*s^2-24*s*P.z-39*s+36*P.z+24 := by
  have hi := h.U
  rw [Model.U,Obstruction.shape,Model.y] at hi
  linear_combination hi

lemma hr :
    16*P.H P.R =
      -8*P.H P.a*(P.j-6*P.z)-8*P.a*(P.H P.j-6*P.H P.z)+
      30*s*P.H s-24*(P.H s*P.z+s*P.H P.z)-39*P.H s+36*P.H P.z := by
  have he := congrArg P.H h.R
  have h_8 : P.H 8 = 0 := Obstruction.numeral _ _
  have h_16 : P.H 16 = 0 := Obstruction.numeral _ _
  have h_6 : P.H 6 = 0 := Obstruction.numeral _ _
  have h_15 : P.H 15 = 0 := Obstruction.numeral _ _
  have h_24 : P.H 24 = 0 := Obstruction.numeral _ _
  have h_39 : P.H 39 = 0 := Obstruction.numeral _ _
  have h_36 : P.H 36 = 0 := Obstruction.numeral _ _
  simp only [map_add,map_sub,map_neg,d_sq,Derivation.leibniz,
    smul_eq_mul,h_8,h_16,h_6,h_15,h_24,h_39,h_36] at he
  linear_combination he

end Leading

end Geometry
end Exceptional
end Shear
end Moving
end Heat.Flows
