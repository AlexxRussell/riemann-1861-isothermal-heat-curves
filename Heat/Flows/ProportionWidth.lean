module

public import Heat.Flows.ProportionMovement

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

lemma dj : (M).δ (M).j = 2*(M).j*(M).w := by
  change n*w S c/S.h*S.D (n^2*S.O) = 2*(n^2*S.O)*(n*w S c)
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,d_sq,h.dn,h.do']
  have hn := h.h_ne
  field_simp
  ring

lemma dw : (M).δ (M).w = -2*(M).i*(M).w := by
  change n*w S c/S.h*S.D (n*w S c) = -2*(n*rate S c*S.O)*(n*w S c)
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.dn,h.d_w]
  have he : rate S c*S.O = w S c*m S/S.h := (eq_div_iff h.h_ne).mpr (equilibrium S c).symm
  rw [mul_assoc n (rate S c),he]
  ring

lemma di : (M).δ (M).i = 2*(M).i*(M).w := by
  rcases h.i with he|⟨he,_⟩
  · rw [he,h.dj]
  rw [he,map_zero,mul_zero,zero_mul]

lemma dl : (M).δ (M).l = 2*(M).x-(M).w*(1+(M).l) := by
  rw [mul_add,mul_one,h.l]
  change n*w S c/S.h*S.D ((S.f+v)/w S c) = 2*(n*a)-(n*w S c+n*(S.f+v))
  simp only [Derivation.leibniz_div,smul_eq_mul,map_add,h.dv,h.d_w]
  have hn := h.h_ne
  have hw := h.w_ne
  field_simp
  linear_combination n*h.shape

end Gauge

end Proportion
end Shear
end Moving
end Heat.Flows
