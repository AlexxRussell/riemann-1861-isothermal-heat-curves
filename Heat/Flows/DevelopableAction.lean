module

public import Heat.Flows.DevelopableEuler

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed


namespace Developable

variable {T δ : Derivation ℤ K K} {z x y a b c d e f u v : K}

variable {t j r : K}

/-- After clearing the pole, the operator acts on x and its first
derivative. Only the first coefficient must have nonzero value. -/
def Leading (T δ : Derivation ℤ K K) (z x t f : K) : Prop :=
  ∃ X Y a b, Regular T z X a ∧ Regular T z Y b ∧ a ≠ 0 ∧ t*f = X*x+Y*δ x

variable [CharZero K] (h : Euler T δ z)
include h

lemma Euler.act (ht : δ t = j*t) (hc : Regular T z (r-j) (r-j)) (hr : r ≠ j)
    (hx : δ (δ x) = 0) (hf : Leading T δ z x t f) :
    Leading T δ z x t (δ f+r*f) := by
  obtain ⟨X,Y,p,q,hX,hY,hp,he⟩ := hf
  have ha := (h.derivative hX).add (hc.mul hX)
  have hb := hX.add ((h.derivative hY).add (hc.mul hY))
  rw [zero_add] at ha hb
  refine ⟨_,_,_,_,ha,hb,mul_ne_zero (sub_ne_zero.mpr hr) hp,?_⟩
  have hd := congrArg δ he
  simp only [map_add,Derivation.leibniz,smul_eq_mul,ht,hx] at hd
  linear_combination hd + (r-j)*he

lemma Euler.exclude (hx : δ (δ x) = 0) (hn : x ≠ 0) (hf : Leading T δ z x t f) :
    f ≠ 0 := by
  obtain ⟨X,Y,p,q,hX,hY,hp,he⟩ := hf
  intro hz
  rw [hz,mul_zero] at he
  have hd := congrArg δ he
  simp only [map_add,Derivation.leibniz,smul_eq_mul,hx,map_zero] at hd
  have hu := (hX.mul (hX.add (h.derivative hY))).sub (hY.mul (h.derivative hX))
  rw [add_zero,mul_zero,sub_zero] at hu
  apply hu.nonzero h.unit (mul_ne_zero hp hp)
  apply mul_right_cancel₀ hn
  linear_combination Y*hd - (X+δ Y)*he

end Developable
end Moving
end Heat.Flows
