module

public import Heat.Flows.ShearGeometryDerivative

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

namespace Geometry
namespace Laws
variable {P : Model K} [CharZero K] (h : Laws P)
include h

omit [CharZero K] in
lemma bs : P.b^2 = P.L-P.a^2 := by linear_combination h.shape

lemma eliminate : (P.L-P.a^2)*P.d^2-P.U^2 = 0 := by
  rw [←h.bs,←h.U,mul_pow,sub_self]


end Laws

end Geometry
end Exceptional
end Shear
end Moving
end Heat.Flows
