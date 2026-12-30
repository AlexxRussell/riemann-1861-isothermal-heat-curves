module

public import Heat.Flows.RulingMotion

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

omit [CharZero K] h in
lemma Affine.avoid {b : K} (hb : S.T b = 0) : param S-b ≠ 0 := by
  intro h'
  exact H.varying ((congrArg S.T (sub_eq_zero.mp h')).trans hb)

omit [CharZero K] in
lemma Affine.scaled :
    product S = -C*u^2*(param S-Q)*(param S-A)*(param S-B) ∧
    residual S = -(C*u)^2*(param S-Q)^2*(param S-B) := by
  have hn := H.avoid h.left
  have hv := h.ratio
  have hs := h.square
  unfold norm at hs
  have hz : S.z * param S = 1 := mul_inv_cancel₀ H.basic.nz
  unfold product residual
  constructor
  · apply mul_left_cancel₀ hn
    linear_combination S.β*hv + C*(param S-Q)*hs
  apply mul_left_cancel₀ (pow_ne_zero 2 hn)
  linear_combination S.z*(S.V*(param S-A)+C*param S*(param S-Q)*S.β)*hv +
    C^2*(param S-Q)^2*hs + C^2*param S*(param S-Q)^2*S.β^2*hz

omit [CharZero K] in
lemma Affine.scale_const : fibre S (-(C*u)^2) = 0 ∧ -(C*u)^2 ≠ 0 := by
  refine ⟨H.fibre_zero.mpr ?_,neg_ne_zero.mpr (pow_ne_zero _ (mul_ne_zero h.scale h.slope))⟩
  simp [h.basic,H.slope,Derivation.leibniz]

end Shear
end Moving
end Heat.Flows
