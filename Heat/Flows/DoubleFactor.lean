module

public import Heat.Flows.DoubleRoot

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


open Nonzero
variable [CharZero K] {S : Frame K} {a u c r : K}

lemma factor (h : Law S a u c) (hu : u ≠ 0) (hq : firstCoeff a S.L = 3*r^2)
    (hk : lastCoeff a S.L (6*S.M*u) = -2*r^3) :
    norm S = -u^2*(param S-(r-2*a/3)/u)^2*(param S-(-2*r-2*a/3)/u) := by
  unfold firstCoeff at hq
  unfold lastCoeff at hk
  rw [h.norm_eq,eval]
  apply mul_left_cancel₀ hu
  rw [show u*(-u^2*(param S-(r-2*a/3)/u)^2*(param S-(-2*r-2*a/3)/u)) =
      -(u*param S+2*a/3-r)^2*(u*param S+2*a/3+2*r) by field_simp; ring]
  linear_combination hk+(u*param S+2*a/3)*hq

end Proportion
end Shear
end Moving
end Heat.Flows
