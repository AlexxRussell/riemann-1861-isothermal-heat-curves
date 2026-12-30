module

public import Heat.Flows.NonzeroInput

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


namespace Nonzero
namespace Pair
variable {P : Model K} {a b : K}
variable (h : Pair P a b)
include h

lemma first :
    P.F^3*(4*a+4)+P.F^2*(4*a*P.δ a+2*P.D a+4*P.δ a)+P.F*P.δ (P.D a) = 0 := by
  have he := h.zero
  rw [Model.B₀,h.left.two,h.da,map_zero] at he
  linear_combination he

lemma second :
    P.F^2*(-8*a*P.δ b-8*a-8*P.δ a*b-8*P.δ b-8)+
      P.F*(-24*a*P.δ a-12*P.D a-12*P.δ a*P.δ b-16*P.δ a-3*P.δ (P.D b))-
      12*(P.δ a)^2-11*P.δ (P.D a) = 0 := by
  have he := h.one
  rw [Model.B₁,h.left.two,h.right.two,h.db,map_zero] at he
  linear_combination he

lemma third :
    -24*P.F^3*b^2+P.F^2*(-48*a*b-44*b*P.δ b)+
      P.F*(-24*a^2-36*a*P.δ b+4*a-36*P.δ a*b-24*P.D b-12*(P.δ b)^2+8*P.δ b+4)-
      24*a*P.δ a-14*P.D a-12*P.δ a*P.δ b+12*P.δ a-7*P.δ (P.D b) = 0 := by
  have he := h.two
  rw [Model.B₂,h.left.two,h.right.two,map_zero] at he
  linear_combination he

end Pair

end Nonzero
end Proportion
end Shear
end Moving
end Heat.Flows
