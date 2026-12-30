module

public import Heat.Flows.ProportionShape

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
variable {S : Frame K} {a u c : K}

variable [CharZero K] (h : Law S a u c)
include h

def da (S : Frame K) := S.D S.A-S.h*S.A

lemma Law.dshape :
    (S.D S.M-2*(S.h-m S-S.Q)*S.M)*S.z +
    (S.D S.L-2*(S.h-2*m S)*S.L+3*S.P*S.M-a*da S)+
    (2*S.P*S.L-4*c*a*S.L+4*c*u*S.M-u*da S)*param S = 0 := by
  have he := congrArg S.D h.shape
  have hs := h.shape
  rw [map_add,d_sq,d_sq,map_add,Derivation.leibniz,smul_eq_mul,smul_eq_mul,
    h.dx,h.dbeta,h.basic.dz,h.drift,h.value] at he
  rw [h.value] at hs
  unfold da
  linear_combination -he + 2*(S.h-2*m S-S.P*param S-2*c*u*(param S)^2)*hs -
    S.M*(3*S.P+2*c*(a+u*param S)+4*c*u*param S)*h.zt

end Proportion
end Shear
end Moving
end Heat.Flows
