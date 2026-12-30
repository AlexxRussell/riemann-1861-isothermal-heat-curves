module

public import Heat.Flows.EulerPoleWeight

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
namespace Lead
variable {S : Frame K} {x r y z a b : K} {m n : ℕ}

lemma derivative (h : Lead S x r m y a) (hr : Coeff S r)
    (Δ : Derivation ℤ K K) (hd : Integral S x r (Δ ((x-r)^m*y)))
    (ht : At S x r (Δ (x-r)) b) :
    Lead S x r (m+1) (Δ y) (-(m : K)*b*a) := by
  obtain ⟨c,hc⟩ := hd
  have H := ((parameter hr).mul hc).sub (((EulerRoot.Value.nat m).mul ht).mul h)
  have he : (x-r)*Δ ((x-r)^m*y)-m*Δ (x-r)*((x-r)^m*y) = (x-r)^(m+1)*Δ y := by
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,pow_succ]
    linear_combination y*d_power Δ (x-r) m
  rw [he,zero_mul,zero_sub,←neg_mul,←neg_mul] at H
  exact H

variable [CharZero K]

lemma transverse (h : Lead S x r m y a) (H : Hyp S x) (hr : Coeff S r) :
    Lead S x r (m+1) (E S y) (-(m : K)*r*a) := by
  apply h.derivative hr (E S) (H.eval_E h.trivial)
  rw [map_sub,H.ex,hr.fixed,sub_zero]
  exact .variable_x

lemma horizontal (h : Lead S x r m y a) (H : Hyp S x) (hr : Coeff S r) :
    Lead S x r (m+1) (D S y) (-(m : K)*(-D S r)*a) := by
  apply h.derivative hr (D S) (H.eval_D h.trivial)
  rw [map_sub,H.dx,zero_sub]
  exact (H.dc hr).neg.val

end Lead

end Exceptional
end Shear
end Moving
end Heat.Flows
