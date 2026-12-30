module

public import Heat.Flows.SixHomogeneous

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Six
open Bivariate Thermal FiniteHeat
open scoped ContDiff

variable {p : Labels} {F : Labels → ℝ}

namespace Pencil
variable (m : Pencil) {f : germs p}


/-- Three free coefficients for degrees two and three together.
The third-order mixed entries lie on one real line. -/
def last (x y : ℝ) := -(m.A*x+2*m.B*y)/m.C

def S := m.B+m.C
def T := -(m.A+m.B)
def R := -(2*m.B*m.S+m.C*m.T)/m.A
def U := m.last m.S m.T

lemma last_identity (hr : m.regular) (x y : ℝ) : m.A*x+2*m.B*y+m.C*m.last x y = 0 := by
  unfold last
  rw [mul_div_cancel₀ _ hr.2.1]
  ring

lemma left_identity (hr : m.regular) : m.A*m.R+2*m.B*m.S+m.C*m.T = 0 := by
  unfold R
  rw [mul_div_cancel₀ _ hr.1]
  ring

lemma middle_identity : (m.A+m.B)*m.S+(m.B+m.C)*m.T = 0 := by unfold S T; ring

lemma mixed_ne (hr : m.regular) : m.S ≠ 0 ∨ m.T ≠ 0 := by
  by_contra! he
  apply hr.2.2
  apply mul_eq_zero.mpr
  right
  unfold S T at he
  linarith

lemma common_factor (hr : m.regular) {r s t u : ℝ}
    (hh : m.A*r+2*m.B*s+m.C*t = 0) (hi : m.A*s+2*m.B*t+m.C*u = 0)
    (hj : (m.A+m.B)*s+(m.B+m.C)*t = 0) :
    ∃ w : ℝ, r = 6*(w*m.R) ∧ s = 6*(w*m.S) ∧ t = 6*(w*m.T) ∧ u = 6*(w*m.U) := by
  have he : s*m.T = t*m.S := by unfold T S; linear_combination -hj
  obtain ⟨w,hs,ht⟩ : ∃ w : ℝ, s = 6*(w*m.S) ∧ t = 6*(w*m.T) := by
    rcases m.mixed_ne hr with h|h
    · refine ⟨s/(6*m.S),by field_simp,?_⟩
      field_simp
      linear_combination -he
    refine ⟨t/(6*m.T),?_,by field_simp⟩
    field_simp
    linear_combination he
  refine ⟨w,mul_left_cancel₀ hr.1 ?_,hs,ht,mul_left_cancel₀ hr.2.1 ?_⟩
  · rw [hs,ht] at hh
    linear_combination hh - 6*w*m.left_identity hr
  rw [hs,ht] at hi
  unfold U
  linear_combination hi - 6*w*m.last_identity hr m.S m.T

end Pencil
end Six
end Heat.Flows
