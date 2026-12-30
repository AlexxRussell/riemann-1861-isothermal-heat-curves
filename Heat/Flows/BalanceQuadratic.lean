module

public import Heat.Flows.BalancePowers

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed


namespace Shear
open Developable Developable.Principal


namespace Proportion

open TranslationODE

variable {δ : Derivation ℤ K K} {a b c t k : K} [CharZero K]

lemma degree_two (ht : δ t = k*t) (hn : t ≠ 0)
    (hd : δ k = 0) (hk : k ≠ 0) (ha : Fraction δ a) (hb : Fraction δ b)
    (hc : Fraction δ c) (he : a+t*b+t^2*c = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  by_cases hz : c = 0
  · simp only [hz,mul_zero,add_zero] at he
    exact ⟨(linear ht hn hd hk ha hb he).1,(linear ht hn hd hk ha hb he).2,hz⟩
  have hp := congrArg δ he
  simp only [map_add,Derivation.leibniz,smul_eq_mul,d_sq,ht,map_zero] at hp
  have h₂ : δ (-(2*k)) = 0 := by simp [Derivation.leibniz,d_two,hd]
  have h₁ : δ (-k) = 0 := by rw [map_neg,hd,neg_zero]
  have hh : (c*δ a-a*δ c+(-(2*k))*(a*c))+t*(c*δ b-b*δ c+(-k)*(b*c)) = 0 := by
    linear_combination c*hp-(δ c+2*c*k)*he
  obtain ⟨ha',hb'⟩ := linear ht hn hd hk
    (((hc.mul ha.derivative).sub (ha.mul hc.derivative)).add
      ((Fraction.basic h₂).mul (ha.mul hc)))
    (((hc.mul hb.derivative).sub (hb.mul hc.derivative)).add
      ((Fraction.basic h₁).mul (hb.mul hc))) hh
  have hua := ha.separate hc hz h₂ (neg_ne_zero.mpr (mul_ne_zero two_ne_zero hk)) ha'
  have hub := hb.separate hc hz h₁ (neg_ne_zero.mpr hk) hb'
  rw [hua,hub,mul_zero,zero_add,zero_add] at he
  exact ⟨hua,hub,(mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hn)⟩

end Proportion
end Shear
end Moving
end Heat.Flows
