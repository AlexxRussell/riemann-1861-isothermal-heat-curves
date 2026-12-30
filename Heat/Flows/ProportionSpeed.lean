module

public import Heat.Flows.ProportionCommuting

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

lemma rx : (M).R (M).x =
    (((M).w-2*(M).i)*(M).l-(M).w)*(M).x-2*(M).L := by
  rw [sub_mul (M).w (2*(M).i),h.l,show 2*(M).i*(M).l = (M).A-2*(M).x by linear_combination -h.A]
  change n*S.R (n*a) = (n*(S.f+v)-(n*S.A-2*(n*a))-n*(S.B*c))*(n*a)-2*(n^2*S.L)
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.rn,h.toLaw.radial.1]
  ring

lemma rL : (M).R (M).L =
    2*((M).w*(M).l-(M).A-(M).w)*(M).L+(M).U := by
  rw [h.l]
  change n*S.R (n^2*S.L) = 2*(n*(S.f+v)-n*S.A-n*(S.B*c))*(n^2*S.L)+6*n^3*S.M*u
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,d_sq,h.rn,h.rshape.1]
  ring

lemma power : 2*(M).L =
    (M).w*(M).l*(M).A-(M).A^2/2-(M).R (M).A-2*(M).θ := by
  rw [h.l]
  change 2*(n^2*S.L) = n*(S.f+v)*(n*S.A)-(n*S.A)^2/2-n*S.R (n*S.A)-2*(n^2*S.B*S.P/2)
  rw [Frame.L,Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.rn]
  ring

end Gauge

end Proportion
end Shear
end Moving
end Heat.Flows
