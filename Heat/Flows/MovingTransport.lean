module

public import Heat.Flows.MovingConnection

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed

variable {S : Frame K} {E : Triad K}

namespace Connection
variable (h : Connection E S)
include h

lemma alongR (a b c : K) :
    act S.R (E.lin a b c) = E.lin (S.R a+a*S.f+b*S.h)
      (S.R b-a*S.B*S.z+b*S.α+c*S.β) (S.R c-b*S.β+c*S.α) := by
  simp only [Triad.lin,act_add,act_smul,h.rr,h.rd,h.rt]
  module

lemma alongD (a b c : K) :
    act S.D (E.lin a b c) = E.lin (S.D a+a*S.h+b*(-S.α/(S.O*S.z))+c*(-S.β/(S.O*S.z)))
      (S.D b+a*S.α-b*S.Y-c*S.V) (S.D c+a*S.β+b*S.V-c*S.Y) := by
  simp only [Triad.lin,act_add,act_smul,h.dr,h.dd,h.dt]
  module

lemma alongT (a b c : K) :
    act S.T (E.lin a b c) = E.lin (S.T a+b*(-S.β/(S.O*S.z))+c*(-S.γ/(S.O*S.z)))
      (S.T b+a*S.β-b*S.V+c*(S.Y-S.F)) (S.T c+a*S.γ+b*(S.F-S.Y)-c*S.V) := by
  simp only [Triad.lin,act_add,act_smul,h.tr,h.td,h.tt]
  module

end Connection

end Moving
end Heat.Flows
