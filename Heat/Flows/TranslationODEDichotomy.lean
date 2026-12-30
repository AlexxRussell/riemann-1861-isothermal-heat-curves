module

public import Heat.Flows.TranslationODEAffine

@[expose] public section

noncomputable section
namespace Heat.Flows

namespace TranslationODE
open Speed
variable {K : Type*} [Field K] [CharZero K]
    {D : Derivation ℤ K K} {x y z w a b c d e f g k l m p q u v t h : K}

/-- Two nonconstant alternatives and one stationary degeneracy. -/
theorem Balance.dichotomy (h : Balance D c u) (hc : D c = 0)
    (hx : D x = -(2*x)) (hn : x ≠ 0) (hp : D (D p) = 0) (hm : p ≠ 0)
    (ha : D (D a) = 0) (hb : D (D b) = 0)
    (he : p*D u + 2*D p*u = a+x*b) :
    D u = c ∨ (D u = 0 ∧ u = -c ∧ c ≠ 0) := by
  have hh := h.affine hc hx hn hp hm ha hb he
  by_cases hz : D u = c
  · exact Or.inl hz
  right
  have hr : (D u-c)*((D u-2*c)*(D u-c)-2*u*(2*D u-c)) = 0 := by
    have H := h.expanded hc
    rw [hh,map_zero] at H
    linear_combination H
  have ht := (mul_eq_zero.mp hr).resolve_left (sub_ne_zero.mpr hz)
  have hv := congrArg D ht
  simp only [map_zero,map_sub,Derivation.leibniz,hc,hh,d_two,smul_eq_mul] at hv
  have h₁ : D u = 0 := by
    have ha' : D u*(2*D u-c) = 0 := by linear_combination -hv/2
    rcases mul_eq_zero.mp ha' with h₁|h₁
    · exact h₁
    rw [h₁,mul_zero,sub_zero] at ht
    have h₂ := (mul_eq_zero.mp ht).resolve_right (sub_ne_zero.mpr hz)
    linear_combination (2*h₁-h₂)/3
  have h₂ : c ≠ 0 := fun he' => hz (h₁.trans he'.symm)
  have h₃ : (2*c)*(u+c) = 0 := by rw [h₁] at ht; linear_combination ht
  exact ⟨h₁,eq_neg_of_add_eq_zero_left
    ((mul_eq_zero.mp h₃).resolve_left (mul_ne_zero (by norm_num) h₂)),h₂⟩

end TranslationODE
end Heat.Flows
