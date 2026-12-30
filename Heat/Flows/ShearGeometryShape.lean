module

public import Heat.Flows.ShearGeometryDifferential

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

lemma inner : P.a*P.c+P.b*P.d = P.R := by
  have hi := congrArg P.H h.shape
  rw [map_add,d_sq,d_sq,Model.L,map_sub,h.ha,h.hb,h.hz] at hi
  have he := h.shape
  rw [Model.R,Model.L]
  rw [Model.L] at he
  linear_combination hi/4-(P.a+(P.r-P.v)/2)*he

lemma U : P.b*P.d = P.U := by rw [Model.U,←h.inner]; ring

lemma un : P.U ≠ 0 := by rw [←h.U]; exact mul_ne_zero h.bn h.dn

lemma et :
    P.a*P.E P.a+P.b*P.E P.b = P.E P.g/2-P.c := by
  have hi := congrArg P.E h.shape
  rw [map_add,d_sq,d_sq,Model.L,map_sub,P.ez] at hi
  linear_combination hi/2

lemma tt :
    P.a*P.T P.a+P.b*P.T P.b = -P.d := by
  have hi := congrArg P.T h.shape
  rw [map_add,d_sq,d_sq,Model.L,map_sub,h.tg,P.tz] at hi
  linear_combination hi/2

end Laws

end Geometry
end Exceptional
end Shear
end Moving
end Heat.Flows
