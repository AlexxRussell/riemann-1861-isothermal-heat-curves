module

public import Heat.Flows.NonzeroLine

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

lemma rj : P.R P.j = 2*P.j*P.w*P.l := by rw [Model.radial,h.Dj,h.dj]; ring

lemma rw : P.R P.w = -2*P.j*P.w*P.l := by rw [Model.radial,h.Dw,h.dw,h.eq]; ring

lemma rF : P.R P.F = 0 := by rw [Model.radial,h.DF,h.flatF,mul_zero,add_zero]

lemma rb (ha : P.δ a = 0) (hb : P.δ b = 0) [CharZero K] : P.R b = -(P.F*b-1)^2 := by
  rw [Model.radial,hb,mul_zero,add_zero,h.riccati ha hb]

end Pair

end Nonzero
end Proportion
end Shear
end Moving
end Heat.Flows
