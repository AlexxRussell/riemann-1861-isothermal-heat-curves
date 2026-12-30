module

public import Heat.Flows.ProportionPower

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


namespace Proportion
namespace Gauge
variable {S : Frame K} {a u c n v : K} [CharZero K] (h : Gauge S a u c n v)
include h

local notation "M" => (normalize S a u c n v)

omit [CharZero K] in
lemma ih : (M).i*S.h = n*c*S.M := by
  rw [iw,← h.scale]
  change n*(S.B*c)*m S = _
  ring

omit [CharZero K] in
lemma i_eq : (M).i = n*c*S.M/S.h := (eq_div_iff h.h_ne).mpr h.ih

omit [CharZero K] in
lemma source : (M).δ (M).A-(M).w*(M).A = n^2*w S c/S.h*da S := by
  change n*w S c/S.h*S.D (n*S.A)-(n*w S c)*(n*S.A) = _
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.dn,da]
  have hn := h.h_ne
  field_simp
  ring

lemma transverse :
    (M).δ (M).L-2*((M).w-2*(M).i)*(M).L+6*(M).i*(M).θ-
      (M).x*((M).δ (M).A-(M).w*(M).A) = 0 := by
  rw [h.source,h.i_eq]
  change n*w S c/S.h*S.D (n^2*S.L)-2*(n*w S c-2*(n*c*S.M/S.h))*(n^2*S.L)+
    6*(n*c*S.M/S.h)*(n^2*S.B*S.P/2)-n*a*(n^2*w S c/S.h*da S) = 0
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,d_sq,h.dn,h.dcoeff.2.1,w,← h.scale]
  have hn := h.h_ne
  field_simp
  ring

end Gauge

end Proportion
end Shear
end Moving
end Heat.Flows
