module

public import Heat.Flows.ShearWeightDrift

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
namespace Hyp
variable {S : Frame K} {x : K} [CharZero K] (h : Hyp S x)
include h

set_option maxHeartbeats 700000 in
lemma action {l m n o t : K} (P : Profile S x l m n o)
    {y : Slice K} (hy : y.Fixed S) (hs : Solution S x (y.eval x) t) :
    t = drive S x o*y.b-l*D S y.a*x+l*W S o 1 y.b*x^2+
      ((p S x+n)*D S y.a+2*m*W S o 1 y.b)*x^3+
      (W S o 2 (D S y.a)+(p S x+n+2*n)*W S o 1 y.b)*x^4+
      W S o 3 (W S o 1 y.b)*x^5 := by
  rw [h.slice_eq hy hs,drive,h.vprofile P,P.velocity]
  simp only [W,map_add,Derivation.leibniz,smul_eq_mul,Derivation.map_intCast]
  push_cast
  ring

end Hyp

end Exceptional
end Shear
end Moving
end Heat.Flows
