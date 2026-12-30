module

public import Heat.Flows.PoleSlope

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


namespace Pole
variable {P : Model K} {δ : Derivation ℤ K K}
    {p x y u v k a b c d f g s q w t : K}

lemma collect (hz : P.δ (P.δ a) = 0) (he : P.B₂ a b = 0) :
    main P.δ b =
      (P.F*(-24*a^2+4*a+4)-24*a*P.δ a-14*P.D a+12*P.δ a)+
      (-48*P.F^2*a-36*P.F*P.δ a)*b+(-36*P.F*a+8*P.F-12*P.δ a)*P.δ b+
      (3-6*a)*P.δ (P.δ b)-24*P.F*P.D b-7*P.δ (P.D b)-
      24*P.F^3*b^2-44*P.F^2*(b*P.δ b)-12*P.F*(b*P.δ (P.δ b))-12*P.F*(P.δ b)^2 := by
  unfold main
  unfold Model.B₂ at he
  rw [hz] at he
  linear_combination -he

end Pole
end Proportion
end Shear
end Moving
end Heat.Flows
