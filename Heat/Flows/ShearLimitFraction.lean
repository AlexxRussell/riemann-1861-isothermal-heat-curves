module

public import Heat.Flows.ShearLimitGerm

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

open Heat.Helmholtz.Null

theorem real (o : Point) : FiveSquares (Frac o) := by
  intro a b c d e he
  obtain ⟨r,hr,h⟩ := clear (o := o) ![a,b,c,d,e]
  obtain ⟨A,hA⟩ := h 0
  obtain ⟨B,hB⟩ := h 1
  obtain ⟨C,hC⟩ := h 2
  obtain ⟨D,hD⟩ := h 3
  obtain ⟨E,hE⟩ := h 4
  have hz : A*A+B*B+C*C+D*D+E*E = 0 := by
    apply incl_inj
    simp only [map_add,map_mul,map_zero,hA,hB,hC,hD,hE]
    change r*a*(r*a)+r*b*(r*b)+r*c*(r*c)+r*d*(r*d)+r*e*(r*e) = 0
    linear_combination r^2*he
  rw [germ_real hz,map_zero] at hA
  exact (mul_eq_zero.mp hA.symm).resolve_left hr

end Proportion
end Shear
end Moving
end Heat.Flows
