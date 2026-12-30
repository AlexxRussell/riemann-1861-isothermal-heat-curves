module

public import Heat.Flows.UnitNormalScale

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

namespace Parallel
variable (h : U.Parallel)
include h

def frameBase (h : U.Parallel) : Base K where
  R := U.H⁻¹ • U.R
  D := U.D
  T := U.T
  preserveR x hx := by
    have ht : U.T (U.R x) = 0 := h.basic.preserveR x hx
    rw [_root_.smul_apply,smul_eq_mul,Derivation.leibniz,Derivation.leibniz_inv,
      h.th,smul_zero,ht,smul_zero,smul_zero,zero_add]
  preserveD := h.basic.preserveD
  comm x hx := by
    have he : U.R (U.D x) - U.D (U.R x) = -2*U.frame.β*U.T x := h.brackets.rd x
    rw [hx,mul_zero,sub_eq_zero] at he
    rw [_root_.smul_apply,_root_.smul_apply,smul_eq_mul,smul_eq_mul,
      Derivation.leibniz,Derivation.leibniz_inv,h.dh,smul_zero,smul_zero,
      add_zero,smul_eq_mul,he]

def surface (h : U.Parallel) : Surface K where
  P := h.frameBase
  g := U.A/U.H
  q := U.q
  c := U.c
  z := U.z
  x := U.frame.x/U.H
  β := U.frame.β/U.H
  Y := U.frame.Y
  V := U.frame.V

lemma normal (x : K) : h.frameBase.R x = U.R x/U.H := by
  change (U.H⁻¹ • U.R) x = _
  rw [_root_.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]

lemma scaled (x : K) : h.frameBase.R (x/U.H) = (U.R x-U.f*x)/U.H^2 := by
  rw [h.normal,h.hf,Derivation.leibniz_div,smul_eq_mul,smul_eq_mul,smul_eq_mul]
  have := h.nzH
  field_simp

omit [CharZero K] in
lemma side_scale (x : K) : U.D (x/U.H) = U.D x / U.H := by
  rw [Derivation.leibniz_div_const _ _ _ h.dh,smul_eq_mul,div_eq_mul_inv,mul_comm]

lemma tangent_scale (x : K) : U.T (x/U.H) = U.T x / U.H := by
  rw [Derivation.leibniz_div_const _ _ _ h.th,smul_eq_mul,div_eq_mul_inv,mul_comm]

end Parallel
end Patch

end Moving
end Heat.Flows
