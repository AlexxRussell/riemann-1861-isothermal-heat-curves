module

public import Heat.Flows.ExponentialZero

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

namespace Model
variable (P : Model K)

def radialX : K := (P.δ P.l+P.w*(1+P.l))/2
def radialL : K :=
  (((P.w-2*P.i)*P.l-P.w)*P.x-(P.D P.x+P.l*P.δ P.x))/2
def radialTheta : K :=
  P.L-P.x^2-P.i*P.F*P.l^2-P.i*(P.D P.l+P.l*P.δ P.l)+P.w*P.x

end Model

namespace Equations
variable {P : Model K} {X Y Z a b c d f g x y z : K}
variable [CharZero K] (h : Equations P)
include h

lemma radialX : P.x = P.radialX := by
  unfold Model.radialX
  linear_combination -h.dl/2

lemma radialL : P.L = P.radialL := by
  have he := h.rx
  rw [Model.radial] at he
  unfold Model.radialL
  linear_combination he/2

omit [CharZero K] in
lemma radialTheta : P.θ = P.radialTheta := by
  have he := h.gamma
  rw [Model.radial,Model.Γ] at he
  unfold Model.radialTheta
  linear_combination he

omit h [CharZero K] in
lemma width_eq (hi : P.i = P.j) : P.w = P.F-P.j := by rw [Model.F,hi,add_sub_cancel_right]

end Equations

end Proportion
end Shear
end Moving
end Heat.Flows
