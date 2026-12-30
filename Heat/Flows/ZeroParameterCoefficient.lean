module

public import Heat.Flows.ZeroParameterComponents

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
variable (p : Profile P a b d) (h : Equations P)
include p h

lemma line_eq : P.j*P.l = line P.j a b d := by
  rw [p.law,line]
  linear_combination a*mul_inv_cancel₀ h.nz

lemma rj : P.R P.j = -2*P.j*line P.j a b d := by
  rw [Model.radial,h.Dj,h.dj,width p.j p.F,← p.line_eq h]
  ring

omit p h in
lemma rc {x : K} (hc : Coefficient P x) : P.R x = P.D x := by
  rw [Model.radial,hc.constant,mul_zero,add_zero]

lemma ra [CharZero K] : P.R a = -8*a^2/3 := (rc p.first).trans (p.kinetics h).1
lemma rb [CharZero K] : P.R b = 12*a*(1-2*b)/7 := (rc p.middle).trans (p.kinetics h).2
omit h in
lemma rd : P.R d = P.D d := rc p.last
lemma rv : P.R (P.D d) = P.D (P.D d) := rc (p.last.along h)

end Profile

end Vanishing
end Proportion
end Shear
end Moving
end Heat.Flows
