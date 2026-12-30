module

public import Heat.Flows.ZeroParameterTaylor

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
variable {P : Model K} {X Y Z a b c d f g x y z : K}

namespace Profile
variable [CharZero K] (p : Profile P a b d) (h : Equations P)
include p h

lemma kinetics : P.D a = -8*a^2/3 ∧ P.D b = 12*a*(1-2*b)/7 := by
  have hn := h.nz
  have hl : P.l = P.j*(a*(P.j⁻¹)^2+b*P.j⁻¹+d) := by
    rw [p.law]
    field_simp
  have he := transform h p.j p.F hl
  unfold Pole.main at he
  simp only [map_add,d_sq,Derivation.leibniz,smul_eq_mul,d_two,p.first.constant,
    p.middle.constant,p.last.constant,p.first.D h,p.middle.D h,p.last.D h,Di h,
    reciprocal h p.j p.F,mul_zero,zero_add,add_zero] at he
  have hh : (24*a*b-12*a+7*P.D b)+P.j⁻¹*(48*a^2+18*P.D a) = 0 := by
    linear_combination he/2
  obtain ⟨hu,hv⟩ := separate h p.j p.F
    (by simp [Derivation.leibniz,p.first.constant,p.middle.constant,p.middle.D h,
      show P.δ 24 = 0 by simpa using P.δ.map_natCast 24,
      show P.δ 12 = 0 by simpa using P.δ.map_natCast 12,
      show P.δ 7 = 0 by simpa using P.δ.map_natCast 7])
    (by simp [Derivation.leibniz,p.first.constant,p.first.D h,
      show P.δ 48 = 0 by simpa using P.δ.map_natCast 48,
      show P.δ 18 = 0 by simpa using P.δ.map_natCast 18]) hh
  exact ⟨by linear_combination hv/18,by linear_combination hu/7⟩

end Profile

end Vanishing
end Proportion
end Shear
end Moving
end Heat.Flows
