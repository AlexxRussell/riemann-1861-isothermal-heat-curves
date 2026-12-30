module

public import Heat.Flows.ProportionFlux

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
namespace Gauge
variable {S : Frame K} {a u c n v : K} [CharZero K] (h : Gauge S a u c n v)
include h

local notation "M" => (normalize S a u c n v)

lemma mixed :
    24*(M).i*(M).Γ*(M).L-(M).U*((M).δ (M).A-(M).w*(M).A-4*(M).i*(M).w) = 0 := by
  rw [h.source,h.i_eq,Model.Γ]
  change 24*(n*c*S.M/S.h)*(n^2*S.B*S.P/2-n*(S.B*c)*(n*a))*(n^2*S.L)-
    6*n^3*S.M*u*(n^2*(S.B*c)/S.h*da S-4*(n*c*S.M/S.h)*(n*(S.B*c))) = 0
  have hn := h.h_ne
  field_simp
  linear_combination 12*n^5*S.B*c*S.M*h.dcoeff.2.2

end Gauge

end Proportion
end Shear
end Moving
end Heat.Flows
