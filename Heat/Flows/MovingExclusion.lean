module

public import Heat.Flows.MovingJacobi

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

lemma shape_data (hb : S.b ≠ 0) : S.x^2 + S.β^2 = S.data.U := by
  rw [h.shape k]
  simp only [Data.U,Frame.data,Frame.w]
  field_simp

set_option maxHeartbeats 640000 in
lemma laws (hb : S.b ≠ 0) : Laws S.data := by
  refine ⟨mul_ne_zero hb h.nz, ?_, h.preserveR, h.preserveD, ?_, ?_, ?_, ?_, h.th,
    ?_, ?_, ?_, h.tQ, h.tL, ?_, h.shape_data k hb, ?_, ?_, h.tw, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change S.T (S.b * S.z) ≠ 0
    rw [Derivation.leibniz,smul_eq_mul,h.tb,smul_zero,add_zero]
    exact mul_ne_zero hb h.varying
  · simp [Frame.data,Derivation.leibniz_div,h.preserveR _ h.tb,h.tb,h.tA]
  · simp [Frame.data,Derivation.leibniz_div,h.preserveD _ h.tb,h.tb]
  · simp [Frame.data,Derivation.leibniz_div,h.tB,h.tb]
  · simp [Frame.data,h.tf,h.tA]
  · simp [Frame.data,half,h.preserveD _ h.tA,Derivation.leibniz,h.th,h.tA]
  · simp [Frame.data,half,h.preserveD _ h.tA]
  · simp [Frame.data,Derivation.leibniz,h.tb,h.tP]
  · simp [Frame.data,Derivation.leibniz_div,h.tM,h.tb]
  · simp only [Frame.data,h.rw,Frame.α]
    unfold Frame.w
    field_simp
    ring
  · simp only [Frame.data,h.dw]
    unfold Frame.w
    field_simp
    ring
  · rw [← h.shape_data k hb]
    simp only [Frame.data,h.rx k,Frame.w]
    field_simp
    ring
  · simp only [Frame.data,k.rb,Frame.γ,Frame.w]
    field_simp
    ring
  · rw [h.F hb]
    exact h.db k
  · rw [h.F hb]
    simp only [Frame.data,Data.W]
    linear_combination tb' k
  · rw [h.F hb]
    exact jac k
  · simp only [Frame.data,Data.W,h.dy k,Frame.w]
    field_simp

/-- No radial drift in the varying-speed case. -/
theorem no_drift : S.b = 0 := by
  by_contra hb
  exact exclusion (h.laws k hb)

end Basic

end Moving
end Heat.Flows
