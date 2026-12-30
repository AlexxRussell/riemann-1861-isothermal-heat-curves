module

public import Heat.Flows.ShearGeometryNorm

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
namespace Model
variable (P : Model K)

def w := -2*P.c+P.g+4*P.z
def rate := P.E P.g-7*P.g
def energy := 2*P.g^2+P.rate*P.z+2*P.w*P.z

end Model

namespace Minimal
variable {P : Model K} [CharZero K] (h : Minimal P)
include h

omit [CharZero K] in
lemma delta : P.δ = 0 := by rw [Model.δ,h.v,h.r]; ring

omit [CharZero K] in
lemma kappa : P.κ = 0 := by simp [Model.κ,h.v]

omit [CharZero K] in
lemma hz' : P.H P.z = -2*P.a*P.z := by rw [h.hz,h.delta]; ring

lemma R : P.R = P.a*(P.g+4*P.z)/2 := by
  rw [Model.R,h.delta,h.hg,h.r,h.v,h.α,h.j]
  ring

lemma U : P.U = P.a*P.w/2 := by rw [Model.U,h.R,Model.w]; ring

lemma an : P.a ≠ 0 := by
  intro he
  apply h.toLaws.un
  rw [h.U,he,zero_mul,zero_div]

omit [CharZero K] in
lemma ha' : P.H P.a = 2*P.a^2-3*P.g-P.z+2*P.c := by
  rw [h.ha,h.r,h.v,h.α,h.j]; ring

omit [CharZero K] in
lemma hL : P.H P.L = 2*P.a*P.z := by rw [Model.L,map_sub,h.hg,h.hz']; ring

omit [CharZero K] in
lemma rate : P.H P.rate = 0 := by
  have h₇ : P.H 7 = 0 := by simpa using P.H.map_natCast 7
  simp [Model.rate,h.he,h.hg,h.tg,h₇,Derivation.leibniz,h.v]

end Minimal

end Geometry
end Exceptional
end Shear
end Moving
end Heat.Flows
