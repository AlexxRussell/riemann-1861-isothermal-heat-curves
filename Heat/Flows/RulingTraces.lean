module

public import Heat.Flows.RulingCoefficients

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed


namespace Shear
variable [CharZero K]
variable {S : Frame K} {a u A B Q C : K}

variable (H : Affine S a u) (h : Repeated S u A B Q C)
include H h

lemma Affine.trace_shear : 2*a+u*(2*A+B) = 0 := by
  have e := H.basic
  have hi := top_two (c₁ := S.L-a^2) (c₂ := -2*a*u) (c₃ := -u^2) H.unit (H.fibre_zero.mpr e.tM)
    (H.fibre_zero.mpr (by simp [e.tL,H.base]))
    (H.fibre_zero.mpr (by simp [Derivation.leibniz,H.base,H.slope,d_two]))
    (H.fibre_zero.mpr (by simp [H.slope])) (k := -u^2)
    (H.fibre_zero.mpr (by simp [H.slope])) (H.fibre_zero.mpr h.left)
    (H.fibre_zero.mpr h.right) (H.fibre_zero.mpr h.left)
    (by rw [← H.norm_eq,h.square]; ring)
  apply mul_left_cancel₀ h.slope
  linear_combination -hi.2

lemma Affine.trace_drift :
    y₂ S a u = C*u ∧ 2*y₁ S a = S.P-C*u*(B+2*Q) := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := H.w_basic
  have hi := top_two H.unit (H.fibre_zero.mpr h₀) (H.fibre_zero.mpr h₁)
    (H.fibre_zero.mpr h₂) (H.fibre_zero.mpr h₃) (k := -C*u^2)
    (H.fibre_zero.mpr (by simp [Derivation.leibniz,H.slope,h.basic]))
    (H.fibre_zero.mpr h.left) (H.fibre_zero.mpr h.right) (H.fibre_zero.mpr h.zero)
    (H.product_eq.symm.trans (H.scaled h).1)
  unfold w₂ w₃ at hi
  have hy : y₂ S a u = C*u := by
    apply mul_left_cancel₀ h.slope
    linear_combination -hi.1
  refine ⟨hy,?_⟩
  rw [hy] at hi
  apply mul_left_cancel₀ h.slope
  linear_combination -2*hi.2 - C*u*H.trace_shear h

end Shear
end Moving
end Heat.Flows
