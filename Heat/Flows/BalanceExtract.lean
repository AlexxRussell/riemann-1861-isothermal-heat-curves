module

public import Heat.Flows.BalanceTwo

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

namespace Equations
variable {P : Model K} {X Y Z a b c d f g x y z : K}
variable [CharZero K] (h : Equations P)
include h

set_option maxHeartbeats 3400000 in
lemma extract (hi : P.i = P.j) (hl : P.l = a+P.j*b) :
    P.B₀ a+P.j*P.B₁ a b+P.j^2*P.B₂ a b = 0 := by
  have he := h.surface hi
  rw [hl,Model.B] at he
  simp only [map_add,map_neg,neg_zero,Derivation.leibniz,smul_eq_mul,d_two,h.dj,h.Dj,h.dw,hi,
    mul_zero,add_zero] at he
  rw [width_eq hi] at he
  unfold Model.B₀ Model.B₁ Model.B₂
  linear_combination he

end Equations

end Proportion
end Shear
end Moving
end Heat.Flows
