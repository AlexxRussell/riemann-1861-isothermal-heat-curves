module

public import Heat.Flows.EulerFormSimple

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
namespace Expansion
variable {S : Frame K} {x a b A B c d f g i : K} [CharZero K]
  (H : Expansion S x a b A B c d f g i)
include H

omit [CharZero K] in
lemma fixed {r : K} (hr : Coeff S r) (hn : r ≠ 0)
    (he : A+B*r+c*r^2+d*r^3+f*r^4+g*r^5+i*r^6 = 0) : E S c = 0 := by
  have hi := congrArg (E S) he
  simp only [map_add,map_zero,Derivation.leibniz,smul_eq_mul,H.cA.fixed,H.cB.fixed,
    H.cd.fixed,H.cf.fixed,H.cg.fixed,H.ci.fixed,hr.fixed,(hr.pow 2).fixed,(hr.pow 3).fixed,
    (hr.pow 4).fixed,(hr.pow 5).fixed,(hr.pow 6).fixed,mul_zero,add_zero,zero_add] at hi
  exact (mul_eq_zero.mp hi).resolve_left (pow_ne_zero _ hn)

lemma double (h : Hyp S x) (k : Measured S x) {r : K}
    (hr : Coeff S r) (hn : r ≠ 0) (hb : b ≠ 0) (hq : a+x*b = b*(x-r)) :
    Bound S x 4 (u S x) := by
  have he : (b^2)⁻¹*((a+x*b)^2*u S x) = (x-r)^2*u S x := by
    rw [hq,mul_pow,mul_assoc,inv_mul_cancel_left₀ (pow_ne_zero _ hb)]
  have hh := (H.eval (r := r)).mul (H.cb.pow 2).inv.val
  have hp : Integral S x r ((x-r)^2*u S x) := by rw [←he,mul_comm]; exact ⟨_,hh⟩
  have hu := h.nonzero hr hn k hp
  have hz : Integral S x r ((x-r)*u S x) :=
    (Integral.var.sub (.const hr)).mul hu
  have ht := Lead.parameter (x := x) hr
  obtain ⟨s,hv⟩ := hu
  have h₀ := (H.cb.val.mul ht).pow 2
  have hk : At S x r ((a+x*b)^2*u S x) ((b*0)^2*s) := by rw [hq]; exact h₀.mul hv
  have h₁ := H.eval.unique hk h.ex h.nz
  rw [mul_zero,zero_pow (by decide : 2 ≠ 0),zero_mul] at h₁
  have h₂ := (H.degree (H.fixed hr hn h₁)).scale (H.cb.pow 2).inv
  rw [he,pow_two,mul_assoc] at h₂
  exact ((h₂.reduce h hr hz).reduce h hr ⟨s,hv⟩)

end Expansion

end Exceptional
end Shear
end Moving
end Heat.Flows
