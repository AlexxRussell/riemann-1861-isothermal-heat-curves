module

public import Heat.Flows.MovingShape

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed

variable {S : Frame K}

namespace Basic
variable (h : Basic S) (k : Curvature S)
include h k

omit h in
lemma jac : S.R S.F + 2*(S.D S.x+S.D S.w) + 2*S.T S.β = 0 := by
  have ht := k.tb
  have hc := k.comm
  have hr := k.rf
  simp only [Frame.α,Frame.γ,map_sub,map_add,Derivation.leibniz,d_two,smul_eq_mul]
    at ht hc hr
  linear_combination ht + hc + hr

lemma dy : S.D S.x = -S.R S.Y - S.D S.A/2 - 2*S.z*S.D S.b - 4*S.w*S.Y - 2*S.β*S.V := by
  have hc := k.comm
  simp only [Frame.α,map_add,half,Derivation.leibniz,d_two,smul_eq_mul,h.dw] at hc
  linear_combination hc

lemma db : S.D S.β = S.T S.x+2*(S.w-S.x)*S.V+(S.h-2*S.F+2*S.Y)*S.β := by
  have hd := k.db
  simp only [Frame.α,Frame.γ,map_add,half,Derivation.leibniz,d_two,smul_eq_mul,h.tA,h.tw] at hd
  linear_combination hd

omit h in
lemma tb' : S.T S.β = S.D S.A/2-S.h*S.A/2-S.D S.x+S.h*S.x-
    2*(S.x+S.w)*(S.F-S.Y)+2*S.β*S.V := by
  have ht := k.tb
  simp only [Frame.α,Frame.γ,map_sub,half] at ht
  linear_combination ht

end Basic

end Moving
end Heat.Flows
