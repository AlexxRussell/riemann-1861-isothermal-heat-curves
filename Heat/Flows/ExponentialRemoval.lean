module

public import Heat.Flows.ExponentialIntegrand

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
variable (h : Equations P)
include h

variable [CharZero K]

lemma remove (hi : P.i = 0) (hx : Line P X) (hn : X ≠ 0)
    (ha : Short P X a) (hb : Short P X b) (hl : P.l = a+P.j*b) : b = 0 := by
  have he : P.x = intercept P a+P.j*slope P b := by
    have h₀ := h.dl
    rw [hl,map_add,Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.dj,h.residue hi] at h₀
    unfold intercept slope
    linear_combination -h₀/2
  have hy := h.highest hi (ha.rational hx hn) (hb.rational hx hn)
    (ha.intercept hx hn) (hb.slope hx hn) (h.D_intercept ha hx hn) (h.D_slope hb hx hn) hl he
  rcases mul_eq_zero.mp hy with hm|hm
  · exact hm
  have he' : P.δ b = -3*b := by
    unfold slope at hm
    linear_combination 2*hm
  exact (hb.rational hx hn).eigen (show P.δ (-3) = 0 by rw [map_neg,d_three,neg_zero])
    (by norm_num) he'

lemma short_zero (hi : P.i = 0) :
    ∃ X, Line P X ∧ X ≠ 0 ∧ Short P X P.l := by
  have hf : P.F ≠ 0 := by rw [Model.F,h.residue hi,hi,add_zero]; exact one_ne_zero
  obtain ⟨X,a,b,hx,hn,ha,hb,hl⟩ := h.decompose hf
  rw [h.remove hi hx hn ha hb hl,mul_zero,add_zero] at hl
  exact ⟨X,hx,hn,hl.symm ▸ ha⟩

end Equations

end Proportion
end Shear
end Moving
end Heat.Flows
