module

public import Heat.Flows.MovingSymmetry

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

lemma rrr : act S.R E.r ⬝ᵥ E.r = S.f*S.O := by
  apply mul_left_cancel₀ (two_ne_zero : (2:K) ≠ 0)
  rw [same,h.m.rr,s.ro,mul_assoc]

lemma drr : act S.D E.r ⬝ᵥ E.r = S.h*S.O := by
  apply mul_left_cancel₀ (two_ne_zero : (2:K) ≠ 0)
  rw [same,h.m.rr,s.do',mul_assoc]

lemma trr : act S.T E.r ⬝ᵥ E.r = 0 := by
  apply mul_left_cancel₀ (two_ne_zero : (2:K) ≠ 0)
  rw [same,h.m.rr,s.to',mul_zero]

omit [CharZero K] in
lemma drd : act S.D E.r ⬝ᵥ E.d = S.α/S.z := (eq_div_iff h.m.nz).mpr s.α

omit [CharZero K] in
lemma drt : act S.D E.r ⬝ᵥ E.t = S.β/S.z := (eq_div_iff h.m.nz).mpr s.β

omit [CharZero K] in
lemma rz : S.R S.z = -2*S.α*S.z := by
  have he := same S.R E.d
  rw [h.rd.2,h.drd s,h.m.dd,Derivation.leibniz_inv,smul_eq_mul] at he
  have := h.m.nz
  field_simp at he
  linear_combination he

lemma trt : act S.T E.r ⬝ᵥ E.t = S.γ/S.z := by
  have he := h.m.divergence P E.r
  rw [s.divr,h.R,h.D,h.T,s.α,h.rrr s,mul_div_cancel_right₀ _ h.m.nzO] at he
  apply (eq_div_iff h.m.nz).mpr
  simp only [Frame.α,Frame.γ] at he ⊢
  linear_combination -he

lemma tdt : act S.T E.d ⬝ᵥ E.t = (S.F-S.Y)/S.z := by
  have he := h.m.divergence P E.d
  rw [s.divd,h.R,h.D,h.T,h.rd.1,h.drr s,mul_div_cancel_right₀ _ h.m.nzO,
    h.diag S.D _ s.dz,div_mul_cancel₀ _ h.m.nz] at he
  apply (eq_div_iff h.m.nz).mpr
  linear_combination -he

end Coordinates

end Moving
end Heat.Flows
