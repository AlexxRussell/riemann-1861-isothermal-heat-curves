module

public import Heat.Flows.DevelopableMixed

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed


namespace Developable

variable [CharZero K]

namespace Axes
variable {U : Space K} {E : Triad K} {F : Plane K} {N : Derivation ℤ K K}
  {w b o x y : K} (H : Axes U E F N w b o)
include H

variable (J : Pair F N w x y)
include J

lemma pw : F.P w = -F.p*w := by
  have he := (J.solve fun _ h => H.mixedP h).1
  linear_combination he

lemma lw_rate : F.L w = -F.q*w := by
  have he := (J.solve fun _ h => H.mixedL h).1
  linear_combination he

lemma ps : F.P F.s = F.l+F.a := by
  have he := (mul_eq_zero.mp (J.solve fun _ h => H.mixedP h).2).resolve_left H.wn
  linear_combination he

lemma ls : F.L F.s = -F.a*F.s := by
  have he := (mul_eq_zero.mp (J.solve fun _ h => H.mixedL h).2).resolve_left H.wn
  linear_combination he

lemma ll_rate : F.L F.l = (F.a+F.q)*F.l := by
  have he := H.lw
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,H.lw_rate J] at he
  apply mul_left_cancel₀ H.wn
  linear_combination he

end Axes

end Developable
end Moving
end Heat.Flows
