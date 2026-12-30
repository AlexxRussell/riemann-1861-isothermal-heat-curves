module

public import Heat.Flows.ExceptionalFrame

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

omit [CharZero K] in
lemma oh : S.O ≠ 0 := (mul_ne_zero_iff.mp h.nonnormal).1

omit [CharZero K] in
lemma hh : S.h ≠ 0 := (mul_ne_zero_iff.mp h.nonnormal).2

omit [CharZero K] in
lemma nz : x ≠ 0 := by
  intro he
  have hi := h.root
  rw [he,zero_pow (by decide),mul_zero] at hi
  exact zero_ne_one hi

lemma root_derivative (δ : Derivation ℤ K K) (a : K) (ha : δ S.O = 2*a*S.O) :
    δ x = -(a*x)/2 := by
  have he := congrArg δ h.root
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,fourth,ha,Derivation.map_one_eq_zero] at he
  apply mul_left_cancel₀ (mul_ne_zero h.oh (pow_ne_zero 3 h.nz))
  linear_combination he/4

lemma tx : S.T x = 0 := by
  simpa using h.root_derivative S.T 0 (by rw [h.basic.tO]; ring)

lemma rx : S.R x = q S*x := by rw [h.root_derivative S.R S.f h.ro,q]; ring

lemma ex : E S x = x := by
  rw [e,h.root_derivative S.D S.h h.side]
  have hn := h.hh
  field_simp

lemma dx : D S x = 0 := by rw [d,h.ex,h.rx]; ring

end Hyp

end Exceptional
end Shear
end Moving
end Heat.Flows
