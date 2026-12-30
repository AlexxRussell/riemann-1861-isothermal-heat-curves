module

public import Heat.Flows.ZeroParameterRepeated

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

set_option maxHeartbeats 2600000 in
lemma stable (ha : a = 0) : Nonzero.disc P.x P.L P.U = 0 := by
  obtain ⟨ht,hg⟩ := p.flat h ha
  rw [p.shape_eq h,p.moment_eq h,p.source_eq h,ht,ha]
  unfold Nonzero.disc
  have he : -(P.j^4*(moment P.j 0 b d (P.D d)+(shape P.j 0 b d)^2/3)/2)*
      (-2+4*b+2*b^2-4*b^3-2*b^2*P.D d-10*b*P.D d+10*P.D d-9*(P.D d)^2/2) = 0 := by
    rw [hg,mul_zero]
  unfold moment shape at he
  unfold source shape moment
  linear_combination he

end Profile

end Vanishing
end Proportion
end Shear
end Moving
end Heat.Flows
