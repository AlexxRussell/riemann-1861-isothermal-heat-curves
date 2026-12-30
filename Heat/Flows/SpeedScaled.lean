module

public import Heat.Flows.SpeedCoeff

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

lemma scaled_sum :
    4*((S.p+2)*S.y+S.v) = S.u*(S.c*
      (-S.δ S.F-2*S.d-2*S.u*S.g-2*S.h*S.p+4*S.F*(S.p+1))) := by
  rw [Data.p,Data.y,Data.v,Data.δ_apply]
  linear_combination S.c*S.u^2*h.transverse_sum +
    S.u*S.c*(4*S.F-8*S.Y-2*S.d)*h.uw

lemma delta_shape : S.δ S.G = 2*S.G*S.logRate + S.u^3*S.R S.U := by
  rw [Data.δ_apply,Data.G,Derivation.leibniz,d_sq,h.ru,smul_eq_mul,smul_eq_mul]
  ring

lemma scaled_shape [CharZero K] :
    2*(S.p*S.y+S.v) = 2*(S.G-S.u^2*S.L)*S.p + (2*S.u*S.f)*S.G +
      S.u^2*S.c*S.P*S.p + (2*S.u*S.c*S.Q)*S.p - S.δ S.G + 2*S.G*S.logRate := by
  rw [h.delta_shape,h.radial_shape,Data.p,Data.y,Data.v,Data.G]
  linear_combination (2*S.u^2*S.c*S.Q*S.x-2*S.u^2*S.c*(S.x*S.Y+S.W))*h.uw

end Laws

end Speed
end Heat.Flows
