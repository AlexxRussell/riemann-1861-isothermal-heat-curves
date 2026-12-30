module

public import Heat.Flows.ProportionSideLaw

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

lemma Law.rshape :
    S.R S.L = 2*(S.f-S.A-S.B*c)*S.L+6*S.M*u ∧
    S.R S.M = (2*S.f-S.A-2*S.B*c+6*a)*S.M := by
  have e := h.basic
  have he := congrArg S.R h.shape
  have hs := h.shape
  rw [map_add,d_sq,d_sq,map_add,Derivation.leibniz,smul_eq_mul,smul_eq_mul,
    h.rx_raw,h.rbeta,h.rz,h.value] at he
  rw [h.value] at hs
  have h6 : S.T 6 = 0 := by simpa using S.T.map_natCast 6
  suffices S.R S.M-(2*S.f-S.A-2*S.B*c+6*a)*S.M = 0 ∧
      S.R S.L-(2*(S.f-S.A-S.B*c)*S.L+6*S.M*u) = 0 from
    ⟨sub_eq_zero.mp this.2,sub_eq_zero.mp this.1⟩
  apply affine_zero e
  · simp [Derivation.leibniz,d_two,h6,e.preserveR _ e.tM,e.tM,e.tf,e.tA,e.tB,h.tc,h.base]
  · simp [Derivation.leibniz,d_two,h6,e.preserveR _ e.tL,e.tL,e.tM,e.tf,e.tA,e.tB,h.tc,h.slope]
  linear_combination -he + 2*(S.f-S.A-S.B*c+2*(a+u*param S))*hs + 6*S.M*u*h.zt

end Proportion
end Shear
end Moving
end Heat.Flows
