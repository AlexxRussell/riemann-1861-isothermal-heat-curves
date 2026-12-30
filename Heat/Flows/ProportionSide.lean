module

public import Heat.Flows.ProportionRadial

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
variable [CharZero K]

lemma quadratic {L : Derivation ℤ K K} {t x y z : K} (ht : L t = 1)
    (hx : L x = 0) (hy : L y = 0) (hz : L z = 0)
    (he : x+t*(y+t*z) = 0) : x = 0 ∧ y = 0 ∧ z = 0 := by
  have hf : t ≠ 0 := by
    intro h
    exact zero_ne_one ((map_zero L).symm.trans ((congrArg L h.symm).trans ht))
  have hr := (Reg.basic (u := t) hy).add (Reg.param.mul (.basic hz))
  have ha : x = 0 := by simpa using ((Reg.basic hx).add (hr.erase)).vanish ht he
  rw [ha,zero_add] at he
  have h₁ := (mul_eq_zero.mp he).resolve_left hf
  have hb : y = 0 := by simpa using hr.vanish ht h₁
  rw [hb,zero_add] at h₁
  exact ⟨ha,hb,(mul_eq_zero.mp h₁).resolve_left hf⟩

variable {S : Frame K} {a u c : K}

variable (h : Law S a u c)
include h

lemma Law.compare {x y z : K} (hx : S.T x = 0) (hy : S.T y = 0) (hz : S.T z = 0)
    (he : x+param S*(y+param S*z) = 0) : x = 0 ∧ y = 0 ∧ z = 0 :=
  quadratic h.toData.unit (h.fibre_zero.mpr hx) (h.fibre_zero.mpr hy) (h.fibre_zero.mpr hz) he

lemma Law.side :
    S.D c = c*(S.Q-S.h) ∧ y₁ S a = S.P/2+c*a ∧ y₂ S a u = c*u := by
  obtain ⟨_,h₁,h₂⟩ := h.y_basic
  have e := h.basic
  obtain ⟨p,q,r⟩ := h.compare (he := h.difference) (by simp [Derivation.leibniz,h.tc,e.preserveD _ h.tc,e.tQ,e.th])
    (by simp [Derivation.leibniz,h.tc,h₁,e.tP,h.base,d_two])
    (by simp [Derivation.leibniz,h.tc,h₂,h.slope,d_four])
  refine ⟨sub_eq_zero.mp p,?_,?_⟩
  · have ht := (mul_eq_zero.mp q).resolve_left h.nz
    linear_combination ht/2
  exact sub_eq_zero.mp ((mul_eq_zero.mp r).resolve_left (mul_ne_zero (by norm_num) h.nz))

end Proportion
end Shear
end Moving
end Heat.Flows
