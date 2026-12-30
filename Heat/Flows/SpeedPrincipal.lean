module

public import Heat.Flows.SpeedSlope

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Speed
variable {K : Type*} [Field K]
variable {T R D : Derivation ℤ K K} {x y z u v w a b c l p q s t : K}

variable {S : Data K}

namespace Laws
variable (h : Laws S)
include h

variable [CharZero K]

lemma m_top : Second S.τ S.u S.p S.m (-10) (-7) 0 := by
  have hd := h.scaling.differentiate_linear h.p_top h.y_top
  have ha := (((h.label.mul h.y_top).scale h.two).add
    (h.y_top.scale (h.regRate.sub (h.basic h.tr)).erase).second).sub hd
  have hb := (ha.sub (((h.basic h.tc).mul (h.basic h.te)).erase.erase.first S.p).second).sub
    ((((h.two.mul (h.basic h.tc)).mul (h.basic h.td)).erase).first S.p).second
  have he := hb.sub (h.v_top.scale h.two)
  rw [h.scaled_m]
  norm_num at he
  exact he

lemma principal : Second S.τ S.u S.p 0 4 (-30) (-24) := by
  have hu : Reg S.τ S.u S.u 0 := .param
  have hz := (Reg.zero S.τ S.u).first S.p
  have h₁ := hz.second.sub (h.m_top.scale h.regG)
  have hg := (hu.mul (h.basic h.tg)).sub (h.two.mul h.regF)
  have h₂ := h₁.add (((h.regG.first S.p).second.sub (h.label.mul h.label)).scale
    ((h.basic h.tc).mul hg).erase)
  have h₃ := h₂.add (((h.y_top.scale h.regG).second.sub (h.label.mul h.second_sum)).scale h.two)
  have h₄ := h₃.add (h.v_top.scale ((h.two.mul h.regG).sub h.regJ))
  have h₅ := h₄.add ((h.label.mul h.y_top).scale h.regJ)
  have he := h₅.add (h.label.scale (((h.basic h.tc).mul h.regN).mul h.inverse_basic).erase).second
  rw [zero_sub,← div_eq_mul_inv,h.scaled_codazzi] at he
  norm_num at he
  exact he

end Laws

end Speed
end Heat.Flows
