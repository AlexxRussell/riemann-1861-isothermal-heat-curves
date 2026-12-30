module

public import Heat.Flows.DevelopableValues

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed


namespace Developable

namespace Axes
variable {U : Space K} {E : Triad K} {F : Plane K} {N : Derivation ℤ K K}
  {w b o x y : K} (H : Axes U E F N w b o)
include H

lemma trace (f : K) : U.lap f =
    F.P (F.P f)+F.L (F.L f)+N (N f) + (F.q-F.a)*F.L f+F.p*F.P f-F.l*w*N f := by
  have hi := H.metric.divergence U (U.grad f)
  rw [div_one,mul_one,mul_one] at hi
  change U.lap f = U.H f E.r E.r+U.H f E.d E.d+U.H f E.t E.t at hi
  have hp := U.twice f E.r E.r
  have hl := U.twice f E.d E.d
  have hn := U.twice f E.t E.t
  rw [H.first,H.pp] at hp
  rw [H.second,H.ll,H.straight,neg_zero,zero_smul] at hl
  rw [H.normal,H.nn] at hn
  have hp' : U.walk (F.a • E.d+(F.l*w) • E.t) f = F.a*F.L f+F.l*w*N f := by
    rw [← H.second,← H.normal]
    simp only [U.walk_apply,add_dotProduct,smul_dotProduct,smul_eq_mul]
  have hn' : U.walk ((-F.p) • E.r+(-F.q) • E.d) f = -F.p*F.P f+(-F.q)*F.L f := by
    rw [← H.first,← H.second]
    simp only [U.walk_apply,add_dotProduct,smul_dotProduct,smul_eq_mul]
  rw [hp'] at hp
  rw [hn'] at hn
  rw [U.walk_apply,zero_dotProduct] at hl
  linear_combination hi - hp - hl - hn

end Axes

end Developable
end Moving
end Heat.Flows
