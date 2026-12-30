module

public import Heat.Flows.ProportionSource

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
namespace Gauge
variable {S : Frame K} {a u c n v : K} [CharZero K] (h : Gauge S a u c n v)
include h

local notation "M" => (normalize S a u c n v)

lemma flux :
    (M).R (M).θ+((M).w+(4*(M).i-(M).w)*(M).l)*(M).θ+2*(M).w*(M).L =
      n^3*(2*S.M-S.B*S.h)*u := by
  have hp : S.R S.P = -4*c*S.L+4*m S*u-2*S.h*u-S.A*S.P := by linear_combination h.rp
  rw [sub_mul (4*(M).i) (M).w,h.l,show 4*(M).i*(M).l = 2*(M).A-4*(M).x by linear_combination -2*h.A]
  change n*S.R (n^2*S.B*S.P/2)+(n*w S c+(2*(n*S.A)-4*(n*a)-n*(S.f+v)))*
    (n^2*S.B*S.P/2)+2*(n*w S c)*(n^2*S.L) = _
  rw [Moving.half,Derivation.leibniz,smul_eq_mul,smul_eq_mul,Derivation.leibniz,
    smul_eq_mul,smul_eq_mul,d_sq,h.rn,h.rb,hp,w,← h.scale]
  ring

lemma force :
    6*(M).i*((M).R (M).θ+((M).w+(4*(M).i-(M).w)*(M).l)*(M).θ+2*(M).w*(M).L)+
      ((M).w-2*(M).i)*(M).U = 0 := by
  rw [h.flux,h.i_eq]
  change 6*(n*c*S.M/S.h)*(n^3*(2*S.M-S.B*S.h)*u)+
    (n*(S.B*c)-2*(n*c*S.M/S.h))*(6*n^3*S.M*u) = 0
  have hn := h.h_ne
  field_simp
  ring

end Gauge

end Proportion
end Shear
end Moving
end Heat.Flows
