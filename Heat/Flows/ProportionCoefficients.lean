module

public import Heat.Flows.ProportionSide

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

lemma Law.drift :
    S.Y = S.Q-m S+(S.P/2+c*S.x)*param S := by
  rw [h.y,h.side.2.1,h.side.2.2,h.value]
  unfold y₀ m
  ring

lemma Law.rx_raw :
    S.R S.x = (S.f-S.A-S.B*c+2*S.x)*S.x-2*S.L := by
  have he := h.toData.rx
  rw [h.drift] at he
  linear_combination he + S.z*h.scale - (S.B*(S.P/2+c*S.x))*h.zt

end Proportion
end Shear
end Moving
end Heat.Flows
