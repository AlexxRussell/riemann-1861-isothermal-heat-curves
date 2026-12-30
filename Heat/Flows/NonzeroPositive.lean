module

public import Heat.Flows.NonzeroRadial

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

lemma rising_x (ha : P.δ a = -P.F) (hb : P.δ b = 1) :
    P.x = (P.w-2*P.j)*P.l/2 := by
  rw [h.radialX,Model.radialX,(h.rising ha hb).2.2]
  ring

lemma rising_l (ha : P.δ a = -P.F) (hb : P.δ b = 1) :
    4*P.L = P.w*(P.w+4*P.j)*P.l^2 := by
  obtain ⟨_,hd,he⟩ := h.rising ha hb
  have hw := h.rx
  have hr : P.R P.l = P.l*(-P.w-2*P.j*P.l) := by rw [Model.radial,hd,he,zero_add]
  rw [h.eq,h.rising_x ha hb] at hw
  simp only [Moving.half,map_sub,Derivation.leibniz,smul_eq_mul,d_two,h.rj,h.rw,hr] at hw
  linear_combination 2*hw

lemma rising_u (ha : P.δ a = -P.F) (hb : P.δ b = 1) :
    P.U = -6*P.j^2*P.w*P.l^3 := by
  obtain ⟨_,hd,he⟩ := h.rising ha hb
  have hr : P.R P.l = P.l*(-P.w-2*P.j*P.l) := by rw [Model.radial,hd,he,zero_add]
  have hu := congrArg P.R (h.rising_l ha hb)
  simp only [map_add,Derivation.leibniz,smul_eq_mul,d_sq,d_four,h.rj,h.rw,hr,h.rL,h.A,
    h.eq,h.rising_x ha hb] at hu
  linear_combination hu/4+P.w*h.rising_l ha hb/2

end Pair

end Nonzero
end Proportion
end Shear
end Moving
end Heat.Flows
