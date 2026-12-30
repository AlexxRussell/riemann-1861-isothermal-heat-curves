module

public import Heat.Flows.DevelopableLimits

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed


namespace Developable

variable {T δ : Derivation ℤ K K} {z x y a b c d e f u v : K}

namespace Euler
variable (h : Euler T δ z)
include h

lemma polynomial (hx : Reg T z x a) : Regular T z (δ x) 0 := by
  induction hx with
  | basic hc => exact h.coeff _ hc
  | param => rw [h.radial]; exact .param
  | add _ _ ix iy => rw [map_add]; simpa only [add_zero] using ix.add iy
  | mul px py ix iy =>
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    simpa only [mul_zero,add_zero] using
      ((Regular.polynomial px).mul iy).add ((Regular.polynomial py).mul ix)
  | neg _ ix => rw [map_neg]; simpa only [neg_zero] using ix.neg

lemma derivative [CharZero K] (hx : Regular T z x a) : Regular T z (δ x) 0 := by
  obtain ⟨u,b,hb,hn,hu⟩ := hx
  have hr : Regular T z x a := ⟨u,b,hb,hn,hu⟩
  have hd := ((h.polynomial hu).sub (hr.mul (h.polynomial hb))).div h.unit
    (.polynomial hb) hn
  have he := (Regular.polynomial hb).nonzero h.unit hn
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,add_sub_cancel_left,
    mul_div_cancel_left₀ _ he,mul_zero,sub_zero,zero_div] at hd
  exact hd

end Euler

end Developable
end Moving
end Heat.Flows
