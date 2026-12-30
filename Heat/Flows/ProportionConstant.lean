module

public import Heat.Flows.ProportionBracket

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

lemma Law.rm : S.R (m S) = S.D S.A/2-S.D a := by
  have he := h.curvature.comm
  have hp : S.R S.P = -4*c*S.L+4*m S*u-2*S.h*u-S.A*S.P := by linear_combination h.rp
  have hw : S.β*S.V = c*eval (param S) S.M (S.L-a^2) (-2*a*u) (-u^2) := by
    rw [← h.norm_eq,← h.det]; rfl
  rw [show -2*S.β*S.V = -2*(S.β*S.V) by ring,hw,eval,h.drift,Frame.α,h.toData.w,
    mul_zero,add_zero,map_add,map_sub,Derivation.leibniz,smul_eq_mul,smul_eq_mul,
    map_add,half,Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.rparam,h.rx_raw,
    h.value,map_add,half,map_add,Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.dparam,
    h.drift,h.value,h.rc,h.rq,hp,h.transverse.2] at he
  linear_combination -he

lemma Law.rm_explicit :
    S.R (m S) = (2*m S-S.h)*a+S.h*S.A/2-c*S.M := by
  rw [h.rm,h.transverse.1]
  ring

end Proportion
end Shear
end Moving
end Heat.Flows
