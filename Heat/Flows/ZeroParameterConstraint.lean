module

public import Heat.Flows.ZeroParameterIntegration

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


namespace Vanishing
variable {P : Model K} {X Y Z a b c d f g x y z : K}

variable [CharZero K] (h : Equations P)
include h

set_option maxHeartbeats 1200000 in
lemma transform (hi : P.i = P.j) (hf : P.F = 0) (hl : P.l = P.j*y) :
    Pole.main P.δ y =
      3*P.δ (P.δ y)-7*P.δ (P.D y)-P.j⁻¹*P.δ (P.δ (P.D y)) := by
  have he := h.surface hi
  rw [hl,Model.B,hf] at he
  simp only [map_add,map_neg,Derivation.leibniz,smul_eq_mul,d_two,h.dj,h.Dj,
    width hi hf,mul_zero,zero_mul,add_zero] at he
  have hn := h.nz
  unfold Pole.main
  apply mul_left_cancel₀ (pow_ne_zero 2 hn)
  linear_combination -he+P.j*P.δ (P.δ (P.D y))*(mul_inv_cancel₀ hn)

end Vanishing
end Proportion
end Shear
end Moving
end Heat.Flows
