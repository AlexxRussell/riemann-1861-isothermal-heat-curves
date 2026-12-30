module

public import Heat.Flows.AdaptedShape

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

def height (S : Frame K) (a u B Q C : K) := S.Q-y₀ S+B*(y₁ S a+C*u*(B+Q))

variable [CharZero K]
variable {S : Frame K} {a u A B Q C y : K}

namespace Tilt
variable (p : Tilt S a u A B Q C y)
include p

lemma drift :  y₁ S a = (S.P-C*u*(B+2*Q))/2 := by
  linear_combination (p.frame.trace_drift p.roots).2/2

lemma side :
    (S.V*param S+y*((S.F-S.Y)*param S))*(1+y^2)+
      (S.D y+y*S.T y)*param S = y*(S.Q-y₀ S)*B := by
  have hf : S.F = S.P*param S+S.Q := by rw [Frame.F,div_eq_mul_inv,param]
  rw [hf,p.frame.y,(p.frame.trace_drift p.roots).1,p.vertical,p.transverse,p.vertical_deriv,
    p.drift,p.relation]
  ring

lemma height_eq :
    ((S.F-S.Y)*param S+(-y)*(S.V*param S))*(1+y^2)+
      (S.T y+(-y)*S.D y)*param S = height S a u B Q C*B := by
  have hf : S.F = S.P*param S+S.Q := by rw [Frame.F,div_eq_mul_inv,param]
  rw [height,hf,p.frame.y,(p.frame.trace_drift p.roots).1,p.vertical,p.transverse,
    p.vertical_deriv,p.drift,p.relation]
  ring

lemma turn :
    (-S.β*param S)*(1+y^2)+S.R y*param S = y*(u*A)*B := by
  rw [p.radial,p.twist,p.relation]
  ring

end Tilt

end Shear
end Moving
end Heat.Flows
