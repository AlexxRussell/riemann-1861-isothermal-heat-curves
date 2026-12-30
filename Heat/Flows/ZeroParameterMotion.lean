module

public import Heat.Flows.ZeroParameterShear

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

lemma rl : P.R P.l = -8*a^2/3*P.j⁻¹+2*a*P.l+12*a*(1-2*b)/7-
    2*line P.j a b d*P.j*d+P.j*P.D d := by
  have hg : P.R (P.j⁻¹) = 2*P.l := by
    rw [Model.radial,Di h,reciprocal h p.j p.F]; ring
  have he := congrArg P.R p.law
  rw [map_add,map_add,Derivation.leibniz,smul_eq_mul,smul_eq_mul,p.ra h,p.rb h,hg,
    Derivation.leibniz,smul_eq_mul,smul_eq_mul,p.rj h,p.rd] at he
  linear_combination he

lemma rx : P.R P.x = ((-8*a^2/3)-(-2*P.j*line P.j a b d)*(b+1)-
    P.j*(12*a*(1-2*b)/7)-3*(P.D d)*P.j^2+12*d*P.j^2*line P.j a b d)/2 := by
  rw [p.shape_eq h,shape]
  simp only [Moving.half,map_sub,map_add,d_sq,Derivation.leibniz,smul_eq_mul,d_three,
    Derivation.map_one_eq_zero,p.ra h,p.rb h,p.rd,p.rj h]
  ring

end Profile

end Vanishing
end Proportion
end Shear
end Moving
end Heat.Flows
