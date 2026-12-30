module

public import Heat.Flows.ProportionScale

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


namespace Proportion
variable {S : Frame K} {a u c : K}

variable [CharZero K] (h : Law S a u c)
include h

lemma Law.rq : S.R S.Q = -2*c*S.M-2*S.D a := by
  have he := h.brackets.rd c
  rw [h.tc,h.rc,h.side.1,Derivation.leibniz,smul_eq_mul,smul_eq_mul,
    Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.rc,h.side.1,map_sub,map_sub,map_sub,
    h.dscale,h.rh,Derivation.leibniz,smul_eq_mul,smul_eq_mul,d_two] at he
  apply mul_left_cancel₀ h.nz
  linear_combination he

lemma Law.rp : S.R S.P+S.A*S.P = -4*c*S.L+4*m S*u-2*S.h*u := by
  have hf := h.equation
  rw [h.value] at hf
  have hz : (leading S*a+middle S)*S.z+(leading S*u+last S) = 0 := by
    linear_combination hf - leading S*u*h.zt
  obtain ⟨hl,hm,hk⟩ := h.toData.coefficients
  have he := (affine_zero h.basic (he := hz)
    (by simp [Derivation.leibniz,hl,hm,h.base])
    (by simp [Derivation.leibniz,hl,hk,h.slope])).2
  rw [leading,last,h.rshape.1,← h.scale] at he
  apply mul_left_cancel₀ h.nonnormal
  linear_combination he

end Proportion
end Shear
end Moving
end Heat.Flows
