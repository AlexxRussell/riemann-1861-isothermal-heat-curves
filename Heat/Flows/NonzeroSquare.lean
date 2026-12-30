module

public import Heat.Flows.NonzeroEvaluate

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

lemma sum : P.δ a+P.F*P.δ b = 0 := by
  have he := congrArg P.δ (congrArg P.δ h.third)
  have nat (n : ℕ) [n.AtLeastTwo] : P.δ (OfNat.ofNat n : K) = 0 := P.δ.map_natCast n
  have hc : P.δ (P.F^3) = 0 := by rw [pow_succ]; simp [Derivation.leibniz,h.flatF]
  simp only [map_add,map_sub,map_neg,Derivation.leibniz,smul_eq_mul,d_sq,nat,hc,
    h.left.two,h.right.two,h.flatF,h.da,h.db,map_zero,mul_zero,zero_add,add_zero,
    sub_zero,neg_zero] at he
  have hh : 48*P.F*(P.δ a+P.F*P.δ b)^2 = 0 := by linear_combination -he
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hh).resolve_left (mul_ne_zero (by norm_num) h.valid))

end Pair

end Nonzero
end Proportion
end Shear
end Moving
end Heat.Flows
