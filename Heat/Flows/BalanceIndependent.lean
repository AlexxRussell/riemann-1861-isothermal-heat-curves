module

public import Heat.Flows.BalanceQuadratic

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

lemma independent (hi : P.i = P.j) (hf : P.F ≠ 0)
    (ha : Fraction P.δ a) (hb : Fraction P.δ b) (hc : Fraction P.δ c)
    (he : a+P.j*b+P.j^2*c = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have he' : (1+P.e)*P.j = P.F*P.e := by
    unfold Model.F
    rw [hi]
    linear_combination -h.we
  have hh : a+P.e*(2*a+P.F*b)+P.e^2*(a+P.F*b+P.F^2*c) = 0 := by
    have ht := congrArg (fun t : K ↦ t^2) he'
    change ((1+P.e)*P.j)^2 = (P.F*P.e)^2 at ht
    linear_combination (1+P.e)^2*he-(1+P.e)*b*he'-c*ht
  have hF := Fraction.basic h.flatF
  have hd : P.δ (2*P.F) = 0 := by simp [Derivation.leibniz,d_two,h.flatF]
  obtain ⟨ua,ub,uc⟩ := degree_two h.de h.e_ne hd (mul_ne_zero two_ne_zero hf)
    ha (((Fraction.two _).mul ha).add (hF.mul hb))
    ((ha.add (hF.mul hb)).add (hF.sq.mul hc)) hh
  rw [ua,mul_zero,zero_add] at ub
  have hb' := (mul_eq_zero.mp ub).resolve_left hf
  rw [ua,hb',mul_zero,zero_add,zero_add] at uc
  exact ⟨ua,hb',(mul_eq_zero.mp uc).resolve_left (pow_ne_zero _ hf)⟩

end Equations

end Proportion
end Shear
end Moving
end Heat.Flows
