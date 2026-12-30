module

public import Heat.Flows.ZeroParameterChoice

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

lemma flat (ha : a = 0) :
    P.D (P.D d) = 0 ∧
    -2+4*b+2*b^2-4*b^3-2*b^2*P.D d-10*b*P.D d+10*P.D d-9*(P.D d)^2/2 = 0 := by
  have he := p.variation h
  rw [ha] at he
  have ht : P.D (P.D d) = 0 := by linear_combination -he/105
  have hu := (p.balance h).2.2.2
  unfold e₅ at hu
  rw [ha,ht] at hu
  exact ⟨ht,by linear_combination hu⟩

end Profile

end Vanishing
end Proportion
end Shear
end Moving
end Heat.Flows
