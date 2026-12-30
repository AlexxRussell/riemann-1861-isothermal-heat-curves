module

public import Heat.Flows.MovingData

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
variable [CharZero K]

omit k [CharZero K] in
lemma zF : S.z*S.F = S.P + S.z*S.Q := by
  rw [Frame.F,mul_add,mul_div_cancel₀ _ h.nz]

set_option maxHeartbeats 640000 in
lemma shape : S.x^2 + S.β^2 = S.L + S.M*S.z + 2*S.w^2 := by
  have ha := k.ra
  have hg := k.rg
  rw [show S.B*S.z*(S.F-S.Y) = S.B*(S.P+S.z*S.Q-S.z*S.Y) by
    rw [← h.zF]; ring] at hg
  simp only [Frame.α,Frame.γ,map_add,map_sub,half,Derivation.leibniz,smul_eq_mul,
    d_two,h.rw] at ha hg
  simp only [Frame.w,Frame.L,Frame.M] at ha hg ⊢
  linear_combination ha/2 + hg/2

lemma rx :
    S.R S.x = S.x^2-S.β^2+(S.f-S.A)*S.x-S.L+S.B*S.P/2+S.B*S.z*(S.Q-S.Y) := by
  have hg := k.rg
  rw [show S.B*S.z*(S.F-S.Y) = S.B*(S.P+S.z*S.Q-S.z*S.Y) by
    rw [← h.zF]; ring] at hg
  simp only [Frame.γ,map_sub,half,Frame.L] at hg ⊢
  linear_combination -hg

end Basic

end Moving
end Heat.Flows
