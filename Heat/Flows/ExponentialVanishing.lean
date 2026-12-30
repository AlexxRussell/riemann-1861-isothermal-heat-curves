module

public import Heat.Flows.ExponentialSeparation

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

lemma residue (hi : P.i = 0) : P.w = 1 :=
  (h.branch.resolve_left fun he ↦ h.nz (he.symm.trans hi)).2

lemma potential (hi : P.i = 0) : P.Γ = P.L-P.x^2 := by
  rw [h.gamma,hi]; ring

lemma eigen (hi : P.i = 0) : P.δ P.Γ = 2*P.Γ := by
  have he := h.transverse
  have hw := h.residue hi
  rw [h.A,hi,hw,mul_zero,zero_mul,add_zero,Derivation.leibniz,smul_eq_mul,
    smul_eq_mul,d_two] at he
  rw [h.potential hi,map_sub,d_sq]
  linear_combination he

lemma basic_ratio (hi : P.i = 0) : P.δ (P.Γ/P.j) = 0 := by
  rw [Derivation.leibniz_div,h.eigen hi,h.dj,h.residue hi]
  ring

lemma moment (hi : P.i = 0) :
    P.δ (P.l*P.x)+P.D P.x+2*P.x+2*P.Γ = 0 := by
  have he := h.rx
  rw [hi,h.residue hi,Model.radial] at he
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.dl,h.residue hi,h.potential hi]
  linear_combination he

end Equations

end Proportion
end Shear
end Moving
end Heat.Flows
