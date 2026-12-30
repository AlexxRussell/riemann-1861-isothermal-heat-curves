module

public import Heat.Flows.ProportionCoefficients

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

lemma Law.tbeta :
    S.T S.β = c*(S.M+2*S.x*u*(param S)^2) := by
  have he := congrArg S.T h.shape
  rw [map_add,map_add,d_sq,d_sq,h.tx,h.basic.tL,Derivation.leibniz,smul_eq_mul,
    smul_eq_mul,h.basic.tM,h.basic.tz,h.ratio] at he
  apply mul_left_cancel₀ h.beta_ne
  linear_combination he/2 + S.M*c*S.β*h.zt

lemma Law.dbeta :
    S.D S.β = (S.h-2*m S-S.P*param S-2*c*u*(param S)^2)*S.β := by
  rw [h.dbeta_raw,h.drift,F_eq]
  ring

lemma Law.dx :
    S.D S.x = (S.h-2*m S-S.P*param S-2*c*u*(param S)^2)*S.x +
      2*c*param S*S.L+c*S.M+(S.D S.A-S.h*S.A)/2 := by
  have he := h.curvature.tb
  rw [h.tbeta,Frame.α,Frame.γ,h.toData.w,mul_zero,add_zero,map_sub,half,h.drift,F_eq,
    h.ratio] at he
  linear_combination he + 2*c*param S*h.shape + 2*c*S.M*h.zt

end Proportion
end Shear
end Moving
end Heat.Flows
