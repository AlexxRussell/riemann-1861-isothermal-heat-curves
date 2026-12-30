module

public import Heat.Flows.ZeroParameterBalance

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

lemma rising (ha : a ≠ 0) :
    b = 1/2 ∧ P.D (P.D d) = 0 ∧ P.D d = 8*a*d/3 := by
  have hb := (p.split h).resolve_left ha
  have hc := p.variation h
  have he := (p.balance h).2.1
  unfold e₃ at he
  rw [hb] at hc he
  have hx : 64*a^2*d-24*a*P.D d+27*P.D (P.D d) = 0 := by
    apply mul_left_cancel₀ ha
    linear_combination -12*he
  have ht : P.D (P.D d) = 0 := by linear_combination hx/42-hc/294
  refine ⟨hb,ht,?_⟩
  apply mul_left_cancel₀ ha
  linear_combination -hx/24+27*ht/24

end Profile

end Vanishing
end Proportion
end Shear
end Moving
end Heat.Flows
