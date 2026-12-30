module

public import Heat.Flows.SpeedCodazzi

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

lemma radial_shape [CharZero K] :
    S.R S.U = 2*S.x*(S.U-S.L)+2*S.f*S.U+S.c*S.P*S.x+2*S.c*S.w*S.Q*S.x -
      2*S.c*S.w*(S.x*S.Y+S.W) := by
  rw [← h.shape,map_add,d_sq,d_sq,h.rx,h.rb,← h.shape,Data.W]
  ring

lemma transverse_sum :
    4*((S.x+2*S.w)*S.Y+S.W) =
    -S.R S.F - 2*S.d*S.w-2*S.g-2*S.h*S.x+4*(S.x+S.w)*S.F := by
  have he := h.jac
  rw [h.dw,h.tb] at he
  linear_combination he

lemma uw : S.u*S.w = 1 := inv_mul_cancel₀ h.nz

lemma un : S.u ≠ 0 := inv_ne_zero h.nz

lemma tu : S.T S.u ≠ 0 := by
  rw [Data.u,Derivation.leibniz_inv,smul_eq_mul]
  exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 (inv_ne_zero h.nz))) h.varying

lemma coord : S.τ S.u = 1 := by rw [Data.τ_apply,inv_mul_cancel₀ h.tu]

omit h in
lemma basic (_h : Laws S) (ha : S.T a = 0) : Reg S.τ S.u a a :=
  .basic (by rw [Data.τ_apply,ha,mul_zero])

end Laws

end Speed
end Heat.Flows
