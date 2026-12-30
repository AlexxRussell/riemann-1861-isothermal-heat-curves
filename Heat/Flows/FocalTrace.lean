module

public import Heat.Flows.FocalAction

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Focal
variable {K : Type*} [Field K]
open Speed

namespace Surface
variable {S : Surface K} {a b : K}

namespace Flat
variable (h : S.Flat)
include h
variable [CharZero K]

set_option maxHeartbeats 640000 in
lemma trace :
    S.P.normal S.g S.e S.lap =
      -(3*S.g*S.P.D S.g+2*S.P.R (S.P.D S.g))*S.z-S.P.D S.g*S.P.R S.z := by
  simp only [Base.normal,h.rl,map_sub,Derivation.leibniz,map_neg,smul_eq_mul,
    d_two,d_four,h.rz,h.rγ,h.rj,h.rdg]
  rw [h.lap_eq,γ,α,e,U]
  ring

lemma parallel : S.P.Parallel S.g S.e S.q S.c S.z (2*S.x) :=
  ⟨h.bracket,h.te,h.speed,h.trace⟩

lemma umbilic (hx : S.x = 0) (hb : S.β = 0) : S.P.D S.g = 0 := by
  have ht := h.tb
  rw [hx,hb,map_zero,γ,hx,sub_zero,Derivation.leibniz_div,d_two,smul_zero,
    sub_zero,smul_eq_mul,smul_eq_mul] at ht
  linear_combination -2*ht

end Flat
end Surface

end Focal
end Heat.Flows
