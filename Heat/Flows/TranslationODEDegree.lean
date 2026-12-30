module

public import Heat.Flows.TranslationODERemoval

@[expose] public section

noncomputable section
namespace Heat.Flows

namespace TranslationODE
open Speed
variable {K : Type*} [Field K] [CharZero K]
    {D : Derivation ℤ K K} {x y z w a b c d e f g k l m p q u v t h : K}

omit [CharZero K] in
lemma cube (D : Derivation ℤ K K) (x : K) : D (x^3) = 3*x^2*D x := by
  rw [pow_succ,Derivation.leibniz,d_sq,smul_eq_mul,smul_eq_mul]; ring

lemma quadratic (h : Balance D c u) (hc : D c = 0) (he : D (D (D u)) = 0) :
    D (D u) = 0 := by
  have hh := h.expanded hc
  let v := D u
  let k := D v
  have hv : D u = v := rfl
  have hk : D v = k := rfl
  have ht : D k = 0 := he
  have h₀ : (4*v - 4*c - 2*u)*u*k + (v-2*c)*(v-c)^2 -
      4*u*v*v + 6*c*u*v - 2*c^2*u = 0 := by
    rw [he,mul_zero,zero_add] at hh
    exact hh
  have h₁ : 5*c^2*k - 2*c^2*v + 6*c*k*u - 12*c*k*v + 6*c*v^2 + 4*k^2*u - 12*k*u*v + 7*k*v^2 - 4*v^3 = 0 := by
    have H := congrArg D h₀
    simp only [map_add,map_sub,map_zero,d_sq,Derivation.leibniz,
      smul_eq_mul,hv,hk,ht,hc,show D 2 = 0 by simpa using D.map_natCast 2,
      show D 4 = 0 by simpa using D.map_natCast 4,
      show D 6 = 0 by simpa using D.map_natCast 6] at H
    linear_combination H
  have h₂ : -2*c^2*k - 12*c*k^2 + 18*c*k*v - 12*k^2*u + 18*k^2*v - 24*k*v^2 = 0 := by
    have H := congrArg D h₁
    simp only [map_add,map_sub,map_zero,d_sq,cube,Derivation.leibniz,
      smul_eq_mul,hv,hk,ht,hc,show D 5 = 0 by simpa using D.map_natCast 5,
      show D 2 = 0 by simpa using D.map_natCast 2,
      show D 6 = 0 by simpa using D.map_natCast 6,
      show D 12 = 0 by simpa using D.map_natCast 12,
      show D 4 = 0 by simpa using D.map_natCast 4,
      show D 7 = 0 by simpa using D.map_natCast 7] at H
    linear_combination H
  have h₃ : 18*c*k^2 + 18*k^3 - 60*k^2*v = 0 := by
    have H := congrArg D h₂
    simp only [map_add,map_sub,map_neg,map_zero,d_sq,Derivation.leibniz,
      smul_eq_mul,hv,hk,ht,hc,show D 2 = 0 by simpa using D.map_natCast 2,
      show D 12 = 0 by simpa using D.map_natCast 12,
      show D 18 = 0 by simpa using D.map_natCast 18,
      show D 24 = 0 by simpa using D.map_natCast 24] at H
    linear_combination H
  have h₄ : -60*k^3 = 0 := by
    have H := congrArg D h₃
    simp only [map_add,map_sub,map_zero,d_sq,cube,Derivation.leibniz,
      smul_eq_mul,hk,ht,hc,show D 18 = 0 by simpa using D.map_natCast 18,
      show D 60 = 0 by simpa using D.map_natCast 60] at H
    linear_combination H
  by_contra hn
  exact (mul_ne_zero (by norm_num) (pow_ne_zero 3 hn)) h₄

end TranslationODE
end Heat.Flows
