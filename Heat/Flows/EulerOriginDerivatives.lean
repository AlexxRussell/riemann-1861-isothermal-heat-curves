module

public import Heat.Flows.EulerPoleNonzero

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
namespace Hyp
variable {S : Frame K} {x : K} [CharZero K] (h : Hyp S x)
include h

lemma origin_E {y a : K} (ha : At S x 0 y a) : At S x 0 (E S y) (E S a) := by
  induction ha with
  | zero => rw [map_zero]; exact .zero
  | @cons c y a hc hd ha ih =>
    rw [zero_mul,add_zero,map_add,Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.ex,mul_comm y]
    simpa only [zero_mul,zero_add,add_zero] using
      (EulerRoot.Value.scalar (h.te hc) hd.derivative).add (ih.lift.add ha.lift)

lemma origin_D {y a : K} (ha : At S x 0 y a) : At S x 0 (D S y) (D S a) := by
  induction ha with
  | zero => rw [map_zero]; exact .zero
  | @cons c y a hc hd ha ih =>
    rw [zero_mul,add_zero,map_add,Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.dx,mul_zero,add_zero]
    simpa only [zero_mul,add_zero] using (EulerRoot.Value.cons (h.td hc)
      (EulerRoot.Value.closed c hc hd h.te h.commute) ih)

lemma power_E (m : ℕ) : E S (x^m) = (m : K)*x^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ,Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.ex,ih]
    push_cast
    ring

lemma power_D (m : ℕ) : D S (x^m) = 0 := by
  simp [Derivation.leibniz_pow,h.dx]

end Hyp

end Exceptional
end Shear
end Moving
end Heat.Flows
