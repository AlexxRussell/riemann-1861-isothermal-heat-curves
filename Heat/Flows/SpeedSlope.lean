module

public import Heat.Flows.SpeedSums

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
lemma y_top : First S.τ S.u S.p S.y (-4) (-3) := by
  have he := (h.first_sum.sub h.second_sum).scale h.inverse_basic
  rw [show (S.p+2)*S.y+S.v-(S.p*S.y+S.v) = 2*S.y by ring,inv_mul_cancel_left₀
    (show (2:K) ≠ 0 by norm_num)] at he
  norm_num at he
  exact he

lemma v_top : Second S.τ S.u S.p S.v 8 10 3 := by
  have he := h.second_sum.second.sub (h.label.mul h.y_top)
  rw [add_comm (S.p*S.y),add_sub_cancel_right] at he
  norm_num at he
  exact he

lemma p_top : Second S.τ S.u S.p (S.δ S.p) 2 7 4 := by
  have hu : Reg S.τ S.u S.u 0 := .param
  have ha := ((h.label.mul h.logRate).add ((h.label.mul h.label).scale h.two)).sub
    (h.regG.first _).second
  have hb := (ha.add (h.label.scale (hu.mul (h.basic h.tf))).second).sub
    ((hu.sq.mul (h.basic h.tL)).first _).second
  have hc := (hb.add ((((hu.sq.mul (h.basic h.tc)).mul (h.basic h.tP)).mul
    h.inverse_basic).first _).second).add
    (((hu.mul (h.basic h.tc)).mul (h.basic h.tQ)).first _).second
  have he := hc.sub h.y_top.second
  rw [h.scaled_p,div_eq_mul_inv]
  norm_num at he
  simpa only [one_div] using he

end Laws

end Speed
end Heat.Flows
