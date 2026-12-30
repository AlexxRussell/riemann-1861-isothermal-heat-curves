module

public import Heat.Flows.ProportionPotential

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
/-- Normalize the radial derivative by a factor independent of
the transverse and fibre directions. -/
structure Gauge (S : Frame K) (a u c n v : K) : Prop extends Law S a u c where
  nn : n ≠ 0
  dn : S.D n = 0
  tn : S.T n = 0
  rn : S.R n = n*v
  branch : (rate S c = 0 ∧ n*w S c = 1) ∨ rate S c = n

variable {S : Frame K} {a u c : K}

variable [CharZero K] (h : Law S a u c)
include h

lemma Law.gauge : ∃ n v, Gauge S a u c n v := by
  by_cases he : rate S c = 0
  · have hd : S.D (w S c) = 0 := by rw [h.d_w,h.rate_zero he,mul_zero]
    have hn := inv_ne_zero h.w_ne
    refine ⟨(w S c)⁻¹,S.R ((w S c)⁻¹)/(w S c)⁻¹,h,hn,?_,?_,
      (mul_div_cancel₀ _ hn).symm,.inl ⟨he,inv_mul_cancel₀ h.w_ne⟩⟩
    · simp [Derivation.leibniz_inv,hd]
    · simp [Derivation.leibniz_inv,h.tw]
  exact ⟨rate S c,S.R (rate S c)/rate S c,h,he,h.constant,h.trate,
    (mul_div_cancel₀ _ he).symm,.inr rfl⟩

end Proportion
end Shear
end Moving
end Heat.Flows
