module

public import Heat.Flows.ProportionGauge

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

omit [CharZero K] in
lemma tv : S.T v = 0 := by
  have hi := h.basic.preserveR _ h.tn
  rw [h.rn,Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.tn,mul_zero,add_zero] at hi
  exact (mul_eq_zero.mp hi).resolve_left h.nn

omit [CharZero K] in
lemma dv : S.D v = 0 := by
  have hi := h.brackets.rd n
  rw [h.tn,h.dn,map_zero,h.rn,Derivation.leibniz,smul_eq_mul,smul_eq_mul] at hi
  apply mul_left_cancel₀ h.nn
  rw [h.dn] at hi
  linear_combination -hi

omit [CharZero K] in
lemma radial : S.R (rate S c) = rate S c*v := by
  rcases h.branch with ⟨he,_⟩|he
  · rw [he,map_zero,zero_mul]
  rw [he,h.rn]

lemma alpha : 2*m S*(S.f+v) = S.h*(S.A-2*a) := by
  have he := h.radial.symm.trans h.rate_r
  unfold rate at he
  apply mul_left_cancel₀ h.nz
  linear_combination 2*he

lemma rw_law : S.R (w S c) = -(S.A-2*a+v)*w S c := by
  rcases h.branch with ⟨he,h₁⟩|he
  · have hi := congrArg S.R h₁
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.rn,Derivation.map_one_eq_zero] at hi
    rw [h.toLaw.half he]
    apply mul_left_cancel₀ h.nn
    linear_combination hi
  have hi := h.compatible
  rw [he,h.rn] at hi
  apply mul_left_cancel₀ h.nn
  linear_combination hi

end Gauge

end Proportion
end Shear
end Moving
end Heat.Flows
