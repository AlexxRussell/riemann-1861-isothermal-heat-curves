module

public import Heat.Flows.ZeroParameterConstant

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

set_option maxHeartbeats 1600000 in
lemma triple (ha : a ≠ 0) : P.L = -P.x^2/3 ∧ P.U = -16*P.x^3/9 := by
  obtain ⟨hb,ht,hv⟩ := p.rising h ha
  rw [p.moment_eq h,p.source_eq h,p.shape_eq h,ht,hv,hb]
  unfold moment source shape
  constructor <;> ring

end Profile

end Vanishing
end Proportion
end Shear
end Moving
end Heat.Flows
