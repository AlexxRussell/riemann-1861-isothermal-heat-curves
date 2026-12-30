module

public import Heat.Flows.ProportionProfile
public import Heat.Flows.TranslationODEPowers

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

/-- An exponential coordinate when F is nonzero. -/
def e := P.j/P.w

/-- This is zero in the vanishing-constant-term case and one otherwise. -/
def ε := P.i/P.j

end Model

namespace Equations
variable {P : Model K} {X Y Z a b c d f g x y z : K}
variable (h : Equations P)
include h

lemma flatF : P.δ P.F = 0 := by rw [Model.F,map_add,h.dw,h.di]; ring
lemma DF : P.D P.F = 0 := by rw [Model.F,map_add,h.Dw,h.Di,zero_add]
lemma tF : P.T P.F = 0 := by rw [Model.F,map_add,h.tw,h.ti,zero_add]
lemma e_ne : P.e ≠ 0 := div_ne_zero h.nz h.width

lemma de : P.δ P.e = 2*P.F*P.e := by
  have he : P.e*P.w = P.j := div_mul_cancel₀ _ h.width
  have hd := congrArg P.δ he
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.dj,h.dw] at hd
  apply mul_right_cancel₀ h.width
  unfold Model.F
  linear_combination hd-2*P.w*he

lemma te : P.T P.e = 0 := by simp [Model.e,Derivation.leibniz_div,h.tj,h.tw]

lemma ie : P.ε*P.j = P.i := div_mul_cancel₀ _ h.nz
lemma we : P.e*P.w = P.j := div_mul_cancel₀ _ h.width
lemma dε : P.δ P.ε = 0 := by
  rw [Model.ε,Derivation.leibniz_div,h.di,h.dj]
  ring
lemma tε : P.T P.ε = 0 := by simp [Model.ε,Derivation.leibniz_div,h.tj,h.ti]

end Equations

end Proportion
end Shear
end Moving
end Heat.Flows
