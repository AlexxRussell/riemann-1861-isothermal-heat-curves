module

public import Heat.Flows.DevelopablePair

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

lemma mixedP (hx : Z F N w x = 0) :
    (F.P w+F.p*w)*F.V x+w*(F.P F.s-F.a-F.l)*F.P x = 0 := by
  have he := H.pnb x
  rw [vertical hx,vertical (H.stableP _ hx),H.rotation,Derivation.leibniz,map_neg,
    smul_eq_mul,smul_eq_mul,F.v x,F.v (F.P x),map_add,Derivation.leibniz,smul_eq_mul,smul_eq_mul] at he
  rw [F.v]
  linear_combination -he + w*H.bracket x

lemma mixedL (hx : Z F N w x = 0) :
    (F.L w+F.q*w)*F.V x+w*(F.L F.s+F.s*F.a)*F.P x = 0 := by
  have he := H.lnb x
  rw [vertical hx,vertical (H.stableL _ hx),H.rotation,Derivation.leibniz,map_neg,
    smul_eq_mul,smul_eq_mul,F.v x,F.v (F.L x),map_add,Derivation.leibniz,smul_eq_mul,smul_eq_mul] at he
  rw [F.v]
  linear_combination -he - w*F.s*H.bracket x

end Axes

end Developable
end Moving
end Heat.Flows
