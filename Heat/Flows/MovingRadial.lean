module

public import Heat.Flows.MovingTrace

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed

variable {P : Space K} {E : Triad K} {S : Frame K}

namespace Coordinates
variable (h : Coordinates P E S)
include h

variable (s : Scales P E S)
include s
variable [CharZero K]

lemma rr : act S.R E.r = E.lin S.f (-(S.B*S.z)) 0 := by
  apply h.m.coeff
  · exact h.rrr s
  · rw [skew S.R h.m.rd,h.rd.1,h.drr s,Frame.B,neg_div,mul_div_cancel_right₀ _ h.m.nz,mul_comm]
  · rw [skew S.R h.m.rt,h.rt.1,h.trr s,neg_zero,zero_div]

lemma dr : act S.D E.r = E.lin S.h S.α S.β := h.m.coeff (h.drr s) (h.drd s) (h.drt s)

lemma tr : act S.T E.r = E.lin 0 S.β S.γ := by
  apply h.m.coeff
  · rw [zero_mul,h.trr s]
  · rw [h.symm,h.drt s]
  · exact h.trt s

lemma rd_vec : act S.R E.d = E.lin S.h S.α (-S.β) := by
  apply h.m.coeff
  · rw [h.rd.1,h.drr s]
  · rw [h.rd.2,h.drd s]
  · rw [skew S.R h.m.dt,h.rt.2,h.symm,h.drt s,neg_div]

lemma rt_vec : act S.R E.t = E.lin 0 S.β S.α := by
  apply h.m.coeff
  · rw [h.rt.1,h.trr s,zero_mul]
  · rw [h.rt.2,h.symm,h.drt s]
  · rw [h.equal_diag,h.rd.2,h.drd s]

end Coordinates

end Moving
end Heat.Flows
