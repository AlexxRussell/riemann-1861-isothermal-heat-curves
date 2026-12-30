module

public import Heat.Flows.ShearTransport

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

def leading (S : Frame K) := 8*S.M+2*S.B*S.h
def middle (S : Frame K) :=
  4*(S.f-S.A)*S.M-2*S.R S.M+2*S.A*S.M-S.B*S.h*S.A+S.B*S.D S.A+S.B*S.R S.Q
def last (S : Frame K) := 4*(S.f-S.A)*S.L-2*S.R S.L+S.B*S.R S.P+S.B*S.A*S.P

variable (H : Data S)
include H

lemma Data.equation :
    (leading S*S.x+middle S)*S.z+last S = 0 := by
  unfold leading middle last
  linear_combination S.B*H.trace - 2*H.radial

omit [CharZero K] in
lemma Data.coefficients :
    S.T (leading S) = 0 ∧ S.T (middle S) = 0 ∧ S.T (last S) = 0 := by
  have h := H.basic
  have h₈ : S.T 8 = 0 := by simpa using S.T.map_natCast 8
  simp [leading,middle,last,d_two,d_four,h₈,Derivation.leibniz,h.tM,h.tB,h.th,h.tf,h.tA,h.tL,h.tP,
    h.preserveR _ h.tM,h.preserveR _ h.tL,h.preserveR _ h.tP,h.preserveR _ h.tQ,
    h.preserveD _ h.tA]

end Shear
end Moving
end Heat.Flows
