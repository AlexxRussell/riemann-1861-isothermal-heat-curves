module

public import Heat.Flows.FocalRigid
public import Heat.Flows.MovingTheorem

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed

open Focal

namespace Patch
variable {U : Patch K} {x y : K} [CharZero K]

/-- A transnormal first label. The normal speed multiplier H is
constant along the perpendicular coordinate and the common fibres. -/
structure Parallel (U : Patch K) : Prop extends U.Regular where
  dh : U.D U.H = 0

namespace Parallel
variable (h : U.Parallel)
include h

lemma th : U.T U.H = 0 := by
  have he := h.toRegular.to'
  rw [O,d_sq] at he
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero two_ne_zero h.nzH)

lemma hf : U.f = U.R U.H / U.H := by
  have := h.nzH
  rw [f,O,d_sq]
  field_simp

omit [CharZero K] in
lemma hh : U.h = 0 := by rw [Patch.h,O,d_sq,h.dh,mul_zero,zero_div]

omit [CharZero K] in
lemma B : U.frame.B = 0 := by
  change U.O * U.h = 0
  rw [h.hh,mul_zero]

lemma bzero : U.b = 0 := by rw [b,h.no_drift,mul_zero,zero_div]

end Parallel
end Patch

end Moving
end Heat.Flows
