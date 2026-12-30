module

public import Heat.Flows.BalanceCore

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

variable {δ : Derivation ℤ K K} {a b c t k : K}

lemma linear (ht : δ t = k*t) (hn : t ≠ 0)
    (hd : δ k = 0) (hk : k ≠ 0) (ha : Fraction δ a) (hb : Fraction δ b)
    (he : a+t*b = 0) : a = 0 ∧ b = 0 := by
  by_cases hz : b = 0
  · simp only [hz,mul_zero,add_zero] at he
    exact ⟨he,hz⟩
  have hp := congrArg δ he
  rw [map_add,Derivation.leibniz,smul_eq_mul,smul_eq_mul,ht,map_zero] at hp
  have hh : b*δ a-a*δ b+(-k)*(a*b) = 0 := by
    linear_combination b*hp-(δ b+b*k)*he
  have hu := ha.separate hb hz (show δ (-k) = 0 by rw [map_neg,hd,neg_zero])
    (neg_ne_zero.mpr hk) hh
  rw [hu,zero_add] at he
  exact ⟨hu,(mul_eq_zero.mp he).resolve_left hn⟩

end Proportion
end Shear
end Moving
end Heat.Flows
