module

public import Heat.Flows.ProportionFrame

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

lemma Law.rbeta : S.R S.β = (S.f-S.A-S.B*c+2*S.x)*S.β := by
  rw [h.toData.rb,h.ratio]
  linear_combination -(S.B*c*S.β)*h.zt

lemma Law.rc : S.R c = c*(S.B*c-S.f-2*a) := by
  have he := h.rv
  rw [h.ratio,Derivation.leibniz,smul_eq_mul,smul_eq_mul,Derivation.leibniz,
    smul_eq_mul,smul_eq_mul,h.rparam,h.rbeta,h.value] at he
  apply mul_left_cancel₀ (mul_ne_zero h.param_ne h.beta_ne)
  linear_combination he

lemma Law.dbeta_raw :
    S.D S.β = (S.h-2*S.F+2*S.Y-2*c*param S*(S.x+u*param S))*S.β := by
  have he := h.curvature.db
  rw [Frame.α,Frame.γ,h.toData.w,mul_zero,add_zero,map_add,half,h.basic.tA,h.tx,h.ratio] at he
  linear_combination he

lemma Law.difference :
    (S.D c-c*(S.Q-S.h)) +
      param S*(c*(2*y₁ S a-S.P-2*c*a)+param S*(4*c*(y₂ S a u-c*u))) = 0 := by
  have he := h.dv
  rw [h.ratio,Derivation.leibniz,smul_eq_mul,smul_eq_mul,Derivation.leibniz,
    smul_eq_mul,smul_eq_mul,h.dparam,h.dbeta_raw,h.value,F_eq] at he
  apply mul_left_cancel₀ (mul_ne_zero h.param_ne h.beta_ne)
  linear_combination he

end Proportion
end Shear
end Moving
end Heat.Flows
