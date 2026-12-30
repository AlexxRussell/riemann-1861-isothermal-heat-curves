module

public import Heat.Flows.SpeedEliminate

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

lemma first_sum [CharZero K] : First S.τ S.u S.p ((S.p+2)*S.y+S.v) 0 0 := by
  have hd := h.scaling.derivative h.regF
  have ha := ((Reg.zero S.τ S.u).first S.p).sub hd
  rw [zero_sub] at ha
  have hb := (ha.sub ((h.two.mul (h.basic h.td)).first S.p)).sub
    ((h.two.mul (h.basic h.tg).erase).first S.p)
  have hc := (hb.sub (h.label.scale (h.two.mul (h.basic h.th)))).add
    ((h.label.add (h.one.first S.p)).scale (h.four.mul h.regF))
  rw [← mul_assoc (2:K) S.u S.g] at hc
  have hf := (hc.scale (h.basic h.tc)).erase
  have hi : Reg S.τ S.u (4:K)⁻¹ 4⁻¹ := .basic (by rw [Derivation.leibniz_inv,d_four,smul_zero])
  have he := hf.scale hi
  rw [← h.scaled_sum,inv_mul_cancel_left₀ (show (4:K) ≠ 0 by norm_num)] at he
  simpa using he

lemma second_sum [CharZero K] : First S.τ S.u S.p (S.p*S.y+S.v) 8 6 := by
  have hu : Reg S.τ S.u S.u 0 := .param
  have hd := h.scaling.derivative h.regG
  have ha := h.label.scale (h.two.mul (h.regG.sub (hu.sq.mul (h.basic h.tL))))
  have hb := (ha.add ((((h.two.mul hu).mul (h.basic h.tf)).mul h.regG).first S.p)).add
    (h.label.scale ((hu.sq.mul (h.basic h.tc)).mul (h.basic h.tP)))
  have hc := (hb.add (h.label.scale (((h.two.mul hu).mul (h.basic h.tc)).mul
    (h.basic h.tQ)))).sub hd
  have he := (hc.add (h.logRate.scale (h.two.mul h.regG))).scale h.inverse_basic
  rw [← h.scaled_shape,inv_mul_cancel_left₀ (show (2:K) ≠ 0 by norm_num)] at he
  norm_num at he
  exact he
end Laws

end Speed
end Heat.Flows
