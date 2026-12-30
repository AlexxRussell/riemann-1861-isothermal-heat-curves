module

public import Heat.Flows.NonzeroForce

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

lemma special_u (ha : P.δ a = 0) (hb : P.δ b = 0) :
    P.U = -6*(b*P.j*P.w)^3 := by
  have hl := h.special_l ha hb
  have he := congrArg P.R hl
  have hn : P.R b = 0 := by rw [h.rb ha hb,h.tuning ha hb]; ring
  simp only [map_neg,d_sq,Derivation.leibniz,smul_eq_mul,d_three,d_four,h.rj,h.rw,hn,
    h.rL,h.A,h.eq,h.flat_x ha hb,h.special ha hb] at he
  have hw := h.tuning ha hb
  rw [Model.F,h.eq] at hw
  have hi := (eq_div_iff (by norm_num : (4:K) ≠ 0)).mpr ((mul_comm P.L _).trans hl)
  rw [hi] at he
  linear_combination he/4+3*P.w*(b*P.j*P.w)^2*hw/2

end Pair

/-- The cubic in the shifted variable has the form -z³+Qz+K. -/
def disc (x L U : K) :=
  4*(L+x^2/3)^3-27*(U/6-2*x*L/3+2*x^3/27)^2

end Nonzero
end Proportion
end Shear
end Moving
end Heat.Flows
