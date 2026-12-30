module

public import Heat.Flows.ZeroParameterMotion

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

lemma moment_eq : P.L = moment P.j a b d (P.D d) := by
  have he := h.rx
  rw [p.rx h,p.j,width p.j p.F,p.shape_eq h] at he
  rw [show (-P.j-2*P.j)*P.l = -3*line P.j a b d by rw [← p.line_eq h]; ring] at he
  unfold shape line at he
  unfold moment
  linear_combination he/2

lemma jr :
    P.j*P.R P.l = -8*a^2/3+2*a*line P.j a b d+P.j*(12*a*(1-2*b)/7)-
      2*line P.j a b d*P.j^2*d+P.j^2*P.D d := by
  rw [p.rl h,← p.line_eq h]
  linear_combination (-8*a^2/3)*mul_inv_cancel₀ h.nz

lemma flux_eq : P.θ = flux P.j a b d (P.D d) := by
  have he := h.gamma
  rw [Model.Γ,p.j,p.F,p.jr h,p.shape_eq h,p.moment_eq h,width p.j p.F] at he
  unfold shape moment line at he
  unfold flux
  linear_combination he

end Profile

end Vanishing
end Proportion
end Shear
end Moving
end Heat.Flows
