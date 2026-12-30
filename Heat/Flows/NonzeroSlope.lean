module

public import Heat.Flows.NonzeroSquare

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


namespace Nonzero
namespace Pair
variable {P : Model K} {a b : K}
variable [CharZero K] (h : Pair P a b)
include h

lemma evolution : P.δ (P.D a) = -2*P.δ a*(P.F+P.δ a) := by
  have he := congrArg P.δ h.first
  have nat (n : ℕ) [n.AtLeastTwo] : P.δ (OfNat.ofNat n : K) = 0 := P.δ.map_natCast n
  have hc : P.δ (P.F^3) = 0 := by rw [pow_succ]; simp [Derivation.leibniz,h.flatF]
  simp only [map_add,Derivation.leibniz,smul_eq_mul,d_sq,nat,hc,h.left.two,
    h.flatF,h.da,map_zero,mul_zero,zero_add,add_zero] at he
  apply mul_left_cancel₀ (mul_ne_zero two_ne_zero (pow_ne_zero 2 h.valid))
  linear_combination he

lemma rates : P.δ a*(P.F+P.δ a) = 0 := by
  have he := congrArg P.δ h.second
  have nat (n : ℕ) [n.AtLeastTwo] : P.δ (OfNat.ofNat n : K) = 0 := P.δ.map_natCast n
  simp only [map_sub,map_add,map_neg,Derivation.leibniz,smul_eq_mul,d_sq,nat,
    h.left.two,h.right.two,h.flatF,h.da,h.db,map_zero,mul_zero,zero_add,add_zero,
    sub_zero,neg_zero] at he
  apply mul_left_cancel₀ (mul_ne_zero (show (16:K) ≠ 0 by norm_num) h.valid)
  linear_combination he+12*P.F*h.evolution+16*P.F*P.δ a*h.sum

end Pair

end Nonzero
end Proportion
end Shear
end Moving
end Heat.Flows
