module

public import Heat.Flows.SpeedJet

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Speed
variable {K : Type*} [Field K]
variable {T R D : Derivation ℤ K K} {x y z u v w a b c l p q s t : K}

variable {S : Data K}

namespace Laws
variable (h : Laws S)
include h

set_option maxHeartbeats 900000 in
lemma scaled_codazzi [CharZero K] :
    -(S.G*S.m) + (S.u*(S.c*(S.u*S.g-2*S.F)))*(S.G-S.p*S.p) +
    2*(S.G*S.y-S.p*(S.p*S.y+S.v)) + (2*S.G-S.J)*S.v + S.J*(S.p*S.y) +
    (S.u*(S.c*S.N/2))*S.p = 0 := by
  have hj : S.J = S.u^2*S.w*(S.M+4*S.w) := by
    rw [Data.J]
    linear_combination -(S.u*S.M+4*(S.u*S.w+1))*h.uw
  rw [hj,Data.G,Data.N,Data.m,Data.p,Data.v,Data.y]
  linear_combination S.c*S.u^4*h.codazzi +
    (2*S.u^3*S.c*(S.U-S.x^2)*S.F -
      2*S.u^3*S.c*(S.U*S.Y-S.x*(S.x*S.Y+S.W)))*h.uw

end Laws

end Speed
end Heat.Flows
