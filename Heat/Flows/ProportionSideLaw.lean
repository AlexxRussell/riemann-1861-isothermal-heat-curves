module

public import Heat.Flows.ProportionRadialLaw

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

lemma Law.transverse :
    S.D a = (S.h-2*m S)*a+c*S.M+(S.D S.A-S.h*S.A)/2 ∧
    S.D u = (S.h+2*S.Q-4*m S)*u-S.P*a+2*c*S.L := by
  have e := h.basic
  have he := h.dx
  rw [h.value,map_add,Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.dparam,h.drift,h.value] at he
  suffices S.D a-((S.h-2*m S)*a+c*S.M+(S.D S.A-S.h*S.A)/2) = 0 ∧
      S.D u-((S.h+2*S.Q-4*m S)*u-S.P*a+2*c*S.L) = 0 from
    ⟨sub_eq_zero.mp this.1,sub_eq_zero.mp this.2⟩
  apply h.coefficients
  · simp [Derivation.leibniz,d_two,half,h.tm,h.tc,e.th,e.tA,e.tM,h.base,
      e.preserveD _ h.base,e.preserveD _ e.tA]
  · simp [Derivation.leibniz,d_two,d_four,h.tc,h.tm,e.th,e.tQ,e.tP,e.tL,h.base,h.slope,
      e.preserveD _ h.slope]
  linear_combination he

end Proportion
end Shear
end Moving
end Heat.Flows
