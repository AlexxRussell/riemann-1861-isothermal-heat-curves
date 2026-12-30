module

public import Heat.Flows.AxisPair

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Quadratic.Axis

/-! A pure square label. The first coordinate can also be a regular
affine label after locally squaring it. -/

def planeCubic (b c e f l r : ℝ) :=
  (c*l-b*r)^3 - (e-f)*(b*e*r^3+c*f*l^3)

set_option maxHeartbeats 3000000 in
lemma plane_entry (a b c e f i j l r s : ℝ) :
    wedge (table s 0 0 0 0 0) (table a b c 0 e f) ![j,0,0] ![i,l,r] 0 =
      j^4 * planeCubic b c e f l r := by
  unfold planeCubic
  simp only [wedge,first,second,table_mul,cross_apply,dot₃,Matrix.cons_val,Pi.add_apply,
    zero_mul,mul_zero,zero_add,add_zero,sub_zero,zero_sub]
  ring

variable {a b c e f u v w : ℝ} {sq : Bool}

def PlaneTest (b c e f v w : ℝ) :=
  ∀ y z, planeCubic b c e f (b+e*y+v) (c+f*z+w) = 0

lemma cubic_left (h : PlaneTest b c e f v w) (he : e ≠ 0) :
    c = 0 ∨ c^2 + f^2 = e*f := by
  have h₀ (l : ℝ) : planeCubic b c e f l (c+w) = 0 := by
    have hh := h ((l-v-b)/e) 0
    rw [mul_div_cancel₀ _ he,mul_zero,add_zero,
      show b+(l-v-b)+v = l by ring] at hh
    exact hh
  have hz : c*(c^2+f^2-e*f) = 0 := by
    have h₁ := h₀ 2
    have h₂ := h₀ 1
    have h₃ := h₀ 0
    have h₄ := h₀ (-1)
    unfold planeCubic at *
    linear_combination (h₁ - 3*h₂ + 3*h₃ - h₄)/6
  exact (mul_eq_zero.mp hz).imp_right sub_eq_zero.mp

lemma cubic_right (h : PlaneTest b c e f v w) (hf : f ≠ 0) :
    b = 0 ∨ b^2 + e^2 = e*f := by
  have h₀ (r : ℝ) : planeCubic b c e f (b+v) r = 0 := by
    have hh := h 0 ((r-w-c)/f)
    rw [mul_div_cancel₀ _ hf,mul_zero,add_zero,
      show c+(r-w-c)+w = r by ring] at hh
    exact hh
  have hz : b*(b^2+e^2-e*f) = 0 := by
    have h₁ := h₀ 2
    have h₂ := h₀ 1
    have h₃ := h₀ 0
    have h₄ := h₀ (-1)
    unfold planeCubic at *
    linear_combination (-h₁ + 3*h₂ - 3*h₃ + h₄)/6
  exact (mul_eq_zero.mp hz).imp_right sub_eq_zero.mp


theorem plane_central (h : PlaneTest b c e f v w) (he : e ≠ 0) (hf : f ≠ 0) :
    (b = 0 ∧ c = 0) ∨ (b ≠ 0 ∧ c = 0 ∧ b^2+e^2 = e*f) ∨
    (c ≠ 0 ∧ b = 0 ∧ c^2+f^2 = e*f) := by
  rcases eq_or_ne b 0 with hb|hb <;> rcases eq_or_ne c 0 with hc|hc
  · exact Or.inl ⟨hb,hc⟩
  · exact Or.inr (Or.inr ⟨hc,hb,(cubic_left h he).resolve_left hc⟩)
  · exact Or.inr (Or.inl ⟨hb,hc,(cubic_right h hf).resolve_left hb⟩)
  have h₁ := (cubic_left h he).resolve_left hc
  have h₂ := (cubic_right h hf).resolve_left hb
  nlinarith [sq_nonneg (e-f),sq_pos_of_ne_zero hb,sq_nonneg c]

theorem plane_single (h : PlaneTest b c e 0 v w) (he : e ≠ 0) :
    c = 0 ∧ (b = 0 ∨ w = 0) := by
  have hc : c = 0 := by
    rcases cubic_left h he with hh|hh
    · exact hh
    nlinarith
  subst c
  refine ⟨rfl,?_⟩
  have hz := h 0 0
  have h₁ : b*(b^2+e^2)*w^3 = 0 := by
    unfold planeCubic at hz
    linear_combination -hz
  have hn : b^2+e^2 ≠ 0 := by nlinarith [sq_pos_of_ne_zero he,sq_nonneg b]
  simpa [mul_eq_zero,hn] using h₁

theorem plane_flat (h : PlaneTest b c 0 0 v w) : c*v = b*w := by
  have hz := h 0 0
  have hh : (c*v - b*w)^3 = 0 := by unfold planeCubic at hz; linear_combination hz
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hh)

end Quadratic.Axis
end Heat.Flows
