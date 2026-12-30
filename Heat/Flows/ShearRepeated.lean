module

public import Heat.Flows.ShearRoots

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed


variable {S : Frame K}

namespace Shear
variable [CharZero K]

/-- A double root A, remaining root B, and the zero Q of the
numerator of the fractional linear law, allowing cancellation. -/
structure Repeated (S : Frame K) (u A B Q C : K) : Prop where
  slope : u ≠ 0
  scale : C ≠ 0
  left : S.T A = 0
  right : S.T B = 0
  zero : S.T Q = 0
  basic : S.T C = 0
  square : norm S = -u^2*(param S-A)^2*(param S-B)
  ratio : S.V*(param S-A) = C*param S*(param S-Q)*S.β

variable {a u : K} (H : Affine S a u)
include H

variable {c l v : K} (h : Cubic.Rates (fibre S) (norm S) (product S) c l v)
include h

lemma Affine.repeated : ∃ A B Q C, Repeated S u A B Q C ∧ A ≠ Q := by
  obtain ⟨hl,hv⟩ := H.rates_ne h
  let A := param S-l⁻¹
  let B := param S-v⁻¹
  let C := c+fibre S c/l
  let q := -fibre S c/l^2
  have hC : C ≠ 0 := H.offset_ne h
  have hq : q ≠ 0 := div_ne_zero (neg_ne_zero.mpr h.varying) (pow_ne_zero _ hl)
  have ha : S.T A = 0 := H.fibre_zero.mp (root H.unit h.left hl)
  have hb : S.T B = 0 := H.fibre_zero.mp (root H.unit h.right hv)
  have hc : S.T C = 0 := H.fibre_zero.mp (h.constant H.norm_ne hl).1
  have he : S.T q = 0 := H.fibre_zero.mp (h.constant H.norm_ne hl).2
  refine ⟨A,B,A-q/C,C,⟨H.slope_ne h,hC,ha,hb,?_,hc,?_,?_⟩,?_⟩
  · simp [ha,hc,he,Derivation.leibniz_div]
  · have ht := H.derivatives_norm.1
    rw [h.third] at ht
    simp only [A,B,sub_sub_cancel]
    field_simp
    linear_combination ht/6
  · rw [H.ratio h.value,show param S-(A-q/C) = param S-A+q/C by ring,show param S-A = l⁻¹ from sub_sub_cancel _ _]
    have ht : C*(l⁻¹+q/C) = c*l⁻¹ := by
      rw [mul_add,mul_div_cancel₀ _ hC]
      unfold C q
      field_simp
      ring
    linear_combination -(param S*S.β)*ht
  intro h₀
  exact div_ne_zero hq hC (by linear_combination h₀)

end Shear
end Moving
end Heat.Flows
