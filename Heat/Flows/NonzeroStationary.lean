module

public import Heat.Flows.NonzeroNegative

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

set_option maxHeartbeats 1600000 in
lemma resonance (ha : P.δ a = 0) (hb : P.δ b = 0) :
    3*P.F*P.j*P.w^2*(P.F*b-2)*(P.F*b-1)^2 = 0 := by
  have he := h.force
  have ht := congrArg P.R (h.flat_theta ha hb)
  have hu := congrArg P.R (h.flat_l ha hb)
  have hn (n : ℕ) [n.AtLeastTwo] : P.R (OfNat.ofNat n : K) = 0 := P.R.map_natCast n
  simp only [map_add,map_sub,Derivation.leibniz,smul_eq_mul,d_sq,hn,h.rj,h.rw,h.rF,
    h.rb ha hb,Derivation.map_one_eq_zero] at ht hu
  rw [h.rL,h.A,h.eq,h.flat_x ha hb] at hu
  have hq := h.flat_l ha hb
  have hy := h.flat_theta ha hb
  rw [h.eq] at he
  rw [h.law,h.fixed ha hb,Equations.width_eq h.eq] at he ht hu
  rw [Equations.width_eq h.eq] at hq hy ⊢
  have hl := (eq_div_iff (by norm_num : (4:K) ≠ 0)).mpr ((mul_comm P.L _).trans hq)
  have hh := (eq_div_iff (by norm_num : (4:K) ≠ 0)).mpr ((mul_comm P.θ _).trans hy)
  rw [hl,hh] at he
  rw [hh] at ht
  rw [hl] at hu
  linear_combination -2*he+3*P.j*ht+(P.F-3*P.j)*hu/2

end Pair

end Nonzero
end Proportion
end Shear
end Moving
end Heat.Flows
