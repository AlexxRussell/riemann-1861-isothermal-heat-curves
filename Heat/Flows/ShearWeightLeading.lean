module

public import Heat.Flows.ShearWeightConstant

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


namespace Exceptional
structure Leading (S : Frame K) (x : K) (P : Table K) : Prop extends System S x P where
  hl : P.l ≠ 0
  hd : P.d = 0
  hr : W S P.o (-1) P.l = P.l*P.Y
  hz : D S P.z = 0
  hi : P.i = P.l*P.Y
  hj : P.j = 2*P.m*P.Y
  hk : P.k = 2*P.n*P.Y
  hL : P.L = W S P.o 2 P.Y+P.Y^2

namespace Chain
variable {S : Frame K} {x : K} {P : Table K} {a b c d : Slice K}
  (h : Chain S x P a b c d)
include h

theorem leading (hl : P.l ≠ 0) : Leading S x P :=
  ⟨h.toSystem,hl,h.zero_drift (h.parallel hl),h.rate hl,h.steady hl,
    leading_i hl,h.leading_j hl,h.leading_k hl,h.leading_L hl⟩

end Chain

end Exceptional
end Shear
end Moving
end Heat.Flows
