module

public import Heat.Flows.MovingRadial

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

omit s [CharZero K] in
lemma normal (a : K) : -(a/S.z) = -a/(S.O*S.z)*S.O := by
  have := h.m.nzO
  field_simp

lemma dd : act S.D E.d = E.lin (-S.α/(S.O*S.z)) (-S.Y) S.V := by
  apply h.m.coeff
  · rw [skew S.D h.m.dr,h.drd s,h.normal]
  · exact h.diag _ _ s.dz
  · rw [skew S.D h.m.dt,h.dt.2,h.diag _ _ s.tz,neg_div,neg_neg]

lemma dt_vec : act S.D E.t = E.lin (-S.β/(S.O*S.z)) (-S.V) (-S.Y) := by
  apply h.m.coeff
  · rw [skew S.D h.m.tr,h.drt s,h.normal]
  · rw [h.dt.2,h.diag _ _ s.tz]
  · rw [h.equal_diag,h.diag _ _ s.dz]

lemma td : act S.T E.d = E.lin (-S.β/(S.O*S.z)) (-S.V) (S.F-S.Y) := by
  apply h.m.coeff
  · rw [skew S.T h.m.dr,h.symm,h.drt s,h.normal]
  · exact h.diag _ _ s.tz
  · exact h.tdt s

lemma tt : act S.T E.t = E.lin (-S.γ/(S.O*S.z)) (S.Y-S.F) (-S.V) := by
  apply h.m.coeff
  · rw [skew S.T h.m.tr,h.trt s,h.normal]
  · rw [skew S.T h.m.td,h.tdt s,← neg_div,neg_sub]
  · rw [h.equal_diag,h.diag _ _ s.tz]

theorem connection : Connection E S :=
  ⟨h.m,h.rr s,h.rd_vec s,h.rt_vec s,h.dr s,h.dd s,h.dt_vec s,h.tr s,h.td s,h.tt s⟩

end Coordinates

end Moving
end Heat.Flows
