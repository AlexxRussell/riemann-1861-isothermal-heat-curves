module

public import Heat.Flows.ShearTrace

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed


variable {S : Frame K}

namespace Shear
variable [CharZero K]

variable (H : Data S)
include H

lemma Data.radial :
    2*S.B*S.z*W S =
      2*(S.f-S.A)*S.L-S.R S.L+S.B*S.P*S.x +
        (2*(S.f-S.A)*S.M-S.R S.M+S.A*S.M+(4*S.M+2*S.B*S.Q)*S.x)*S.z := by
  have hh := congrArg S.R H.shape
  simp only [pow_two,map_add,Derivation.leibniz,smul_eq_mul,
    H.rz,H.rx,H.rb] at hh
  unfold W
  linear_combination -hh + (2*(S.f-S.A)+4*S.x)*H.shape

end Shear
end Moving
end Heat.Flows
