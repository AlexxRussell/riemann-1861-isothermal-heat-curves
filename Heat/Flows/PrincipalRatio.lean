module

public import Heat.Flows.PrincipalGauss

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed


namespace Developable

namespace Principal

namespace Adapted
variable {A : Leaf K} (h : Adapted A)
include h

lemma js : A.j = A.s*A.g := (div_mul_cancel₀ _ h.g).symm

lemma ks [CharZero K] : A.k = A.s*A.j := by
  apply mul_right_cancel₀ h.g
  rw [mul_comm A.s A.j,mul_assoc,← h.js,mul_comm A.k,← h.rank_one,sq]

lemma zs : A.fibre A.s = 0 := by
  simp [Leaf.s,Derivation.leibniz_div,h.j',h.g']

lemma ns : A.N A.s = -A.y*A.D A.s := by
  have he := h.zs
  rw [A.fibre_apply] at he
  linear_combination he

variable {t : K} (ht : t^2*(1+A.s^2) = 1)
include ht

omit h in
lemma nz : t ≠ 0 := by
  intro hz
  rw [hz,zero_pow (by decide : 2 ≠ 0),zero_mul] at ht
  exact zero_ne_one ht

omit h in
lemma norm : 1+A.s^2 ≠ 0 := by
  intro hz
  rw [hz,mul_zero] at ht
  exact zero_ne_one ht

lemma zt [CharZero K] : A.fibre t = 0 := by
  have he := congrArg A.fibre ht
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,d_sq,map_add,Derivation.map_one_eq_zero,
    d_sq,h.zs] at he
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero (nz ht)) (norm ht))
  linear_combination he

end Adapted

end Principal
end Developable
end Moving
end Heat.Flows
