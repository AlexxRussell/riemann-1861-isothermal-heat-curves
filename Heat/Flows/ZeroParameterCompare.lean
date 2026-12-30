module

public import Heat.Flows.ZeroParameterCubic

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

open TranslationODE


namespace Vanishing
namespace Profile
variable {P : Model K} {a b d : K}
variable [CharZero K] (p : Profile P a b d) (h : Equations P)
include p h

set_option maxHeartbeats 3200000 in
lemma comparison :
    P.j^2*e₂ a b+P.j^3*e₃ a b d (P.D d) (P.D (P.D d))+
    P.j^4*e₄ a b d (P.D d) (P.D (P.D d))+P.j^5*e₅ a b d (P.D d) (P.D (P.D d)) = 0 := by
  have he := h.mixed
  rw [p.j,Model.Γ,width p.j p.F,p.flux_eq h,p.moment_eq h,p.shape_eq h,p.source_eq h,
    p.δA h,p.trace h] at he
  unfold moment shape flux source at he
  unfold e₂ e₃ e₄ e₅
  linear_combination he

end Profile

end Vanishing
end Proportion
end Shear
end Moving
end Heat.Flows
