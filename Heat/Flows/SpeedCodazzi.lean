module

public import Heat.Flows.SpeedRelations

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Speed
variable {K : Type*} [Field K]
variable {T R D : Derivation ℤ K K} {x y z u v w a b c l p q s t : K}

variable {S : Data K}

namespace Laws
variable (h : Laws S)
include h

lemma tangent_shape :
    2*S.x*S.T S.x + 2*S.β*S.T S.β = 2*S.V*S.w*(S.M+4*S.w) := by
  have he := congrArg S.T h.shape
  simp only [Data.U,map_add,d_sq,Derivation.leibniz,smul_eq_mul,h.tL,h.tM,d_two,h.tw] at he
  linear_combination he

lemma side_shape :
    2*S.x*S.D S.x + 2*S.β*S.D S.β = S.side + 2*S.Y*S.w*(S.M+4*S.w) := by
  have he := congrArg S.D h.shape
  simp only [Data.U,map_add,d_sq,Derivation.leibniz,smul_eq_mul,d_two,h.dw] at he
  unfold Data.side
  linear_combination he

variable [CharZero K]
set_option maxHeartbeats 800000 in
/-- Eliminate the tangential derivatives by differentiating the squared
shape in the two transverse directions. The term xY + W is affine in x. -/
lemma codazzi :
    -S.U*S.D S.x + (S.U-S.x^2)*(S.g-2*S.w*S.F) +
    2*S.w*(S.U*S.Y-S.x*(S.x*S.Y+S.W)) +
    (2*S.U-S.w*(S.M+4*S.w))*S.W + S.x*S.w*S.Y*(S.M+4*S.w) + S.x*S.side/2 = 0 := by
  have ht := h.tangent_shape
  have hd := h.side_shape
  rw [h.tb] at ht
  rw [h.db] at hd
  rw [← h.shape]
  unfold Data.W at ht ⊢
  linear_combination S.β*ht/2 - S.x*hd/2

end Laws

end Speed
end Heat.Flows
