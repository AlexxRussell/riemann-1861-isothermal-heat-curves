module

public import Heat.Flows.BalanceShift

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

set_option maxHeartbeats 2600000 in
lemma surface (hi : P.i = P.j) : P.B P.l = 0 := by
  have he := h.transverse
  rw [h.A,h.radialTheta,Model.radialTheta,h.radialL,Model.radialL,h.radialX,Model.radialX] at he
  simp only [Moving.half,map_zero,map_neg,neg_zero,map_sub,map_add,Derivation.leibniz,smul_eq_mul,d_two,
    Derivation.map_one_eq_zero,h.dw,h.Dw,hi,h.dj,← h.commute h.tl] at he
  unfold Model.B
  rw [width_eq hi] at he
  linear_combination 4*he

end Equations

end Proportion
end Shear
end Moving
end Heat.Flows
