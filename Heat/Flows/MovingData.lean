module

public import Heat.Flows.MovingLaws

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed

variable {S : Frame K}

lemma half (D : Derivation ℤ K K) (a : K) : D (a/2) = D a / 2 := by
  simp [div_eq_mul_inv,Derivation.leibniz,Derivation.leibniz_inv,smul_eq_mul,d_two,mul_comm]

namespace Basic
variable (h : Basic S)
include h

lemma tB : S.T S.B = 0 := by simp [Frame.B,Derivation.leibniz,h.tO,h.th]

lemma tL : S.T S.L = 0 := by
  simp [Frame.L,half,map_sub,Derivation.leibniz,h.preserveR _ h.tA,h.tf,h.tA,h.tB,h.tP]

lemma tM : S.T S.M = 0 := by
  simp [Frame.M,half,Derivation.leibniz,h.preserveR _ h.tb,h.preserveD _ h.tB,
    h.tf,h.tb,h.tB,h.tQ,h.th]

lemma rw : S.R S.w = S.b*(-2*S.α*S.z)+S.z*S.R S.b := by
  rw [Frame.w,Derivation.leibniz,h.rz,smul_eq_mul,smul_eq_mul]

lemma dw : S.D S.w = 2*S.Y*S.w + S.z*S.D S.b := by
  rw [Frame.w,Derivation.leibniz,h.dz,smul_eq_mul,smul_eq_mul]
  ring

lemma tw : S.T S.w = 2*S.V*S.w := by
  rw [Frame.w,Derivation.leibniz,h.tz,h.tb,smul_eq_mul,smul_eq_mul]
  ring

lemma F (hb : S.b ≠ 0) : S.data.F = S.F := by
  simp only [Data.F,Data.u,Frame.data,Frame.F,Frame.w]
  have := h.nz
  field_simp

end Basic

end Moving
end Heat.Flows
