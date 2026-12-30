module

public import Heat.Flows.MovingTransport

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

variable (k : Brackets S)
include k

lemma ra (hz : S.D S.z = 2*S.Y*S.z) :
    S.R S.α = -(S.D S.B-S.h*S.B)*S.z-S.B*S.z*S.Y-S.α^2+S.f*S.α-3*S.β^2 := by
  have he := congrArg (coord S.z E.d) (k.rd' E.r)
  simp only [h.dr,h.rr,h.tr,h.alongR,h.alongD,map_sub,map_smul,smul_eq_mul,h.m.proj_d,
    map_neg,Derivation.leibniz,hz] at he
  linear_combination he

lemma rb : S.R S.β = (S.f-2*S.γ)*S.β-S.B*S.z*S.V := by
  have he := congrArg (coord S.z E.t) (k.rd' E.r)
  simp only [h.dr,h.rr,h.tr,h.alongR,h.alongD,map_sub,map_smul,smul_eq_mul,h.m.proj_t,
    map_zero] at he
  linear_combination he

lemma rg : S.R S.γ = S.β^2-S.γ^2+S.f*S.γ-S.B*S.z*(S.F-S.Y) := by
  have he := congrArg (coord S.z E.t) (k.rt' E.r)
  simp only [h.rr,h.tr,h.alongR,h.alongT,map_sub,map_smul,smul_eq_mul,h.m.proj_t,
    map_zero] at he
  linear_combination he

end Connection

end Moving
end Heat.Flows
