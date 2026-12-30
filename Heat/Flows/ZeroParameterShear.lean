module

public import Heat.Flows.ZeroParameterCoefficient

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


namespace Vanishing
namespace Profile
variable {P : Model K} {a b d : K}
variable [CharZero K] (p : Profile P a b d) (h : Equations P)
include p h

lemma shape_eq : P.x = shape P.j a b d := by
  rw [h.radialX,Model.radialX,width p.j p.F,p.law]
  simp only [map_add,Derivation.leibniz,smul_eq_mul,p.first.constant,p.middle.constant,
    p.last.constant,h.dj,width p.j p.F,reciprocal h p.j p.F]
  unfold shape
  linear_combination -a*mul_inv_cancel₀ h.nz/2

lemma trace : P.A = 3*a+P.j*(b-1)-d*P.j^2 := by
  rw [h.A,p.shape_eq h,p.j,mul_assoc 2 P.j,p.line_eq h,shape,line]
  ring

lemma δA : P.δ P.A = -2*P.j^2*(b-1)+4*d*P.j^3 := by
  rw [p.trace h]
  simp only [map_add,map_sub,d_sq,Derivation.leibniz,smul_eq_mul,d_three,p.first.constant,
    p.middle.constant,p.last.constant,Derivation.map_one_eq_zero,h.dj,width p.j p.F]
  ring

end Profile

end Vanishing
end Proportion
end Shear
end Moving
end Heat.Flows
