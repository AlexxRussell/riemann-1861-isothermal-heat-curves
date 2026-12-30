module

public import Heat.Flows.PrincipalAxes

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed


namespace Developable

namespace Principal

namespace Adapted
variable {A : Leaf K} (h : Adapted A)
include h

variable {t : K} (ht : t^2*(1+A.s^2) = 1)
include ht

omit h in
lemma independent {x y : K} (hn : A.R x*A.D y ≠ A.R y*A.D x) :
    (A.F t).P x*(A.F t).L y ≠ (A.F t).P y*(A.F t).L x := by
  intro he
  simp only [A.P_apply,A.L_apply] at he
  apply hn
  linear_combination he - (A.R x*A.D y-A.R y*A.D x)*ht

omit h in
lemma jet {x : K} (hx : A.fibre x = 0) (hx' : A.fibre (A.U.lap x) = 0)
    (hx'' : A.fibre (A.U.lap (A.U.lap x)) = 0) :
    HeatJet A.U (A.F t) A.N (A.w t) x := by
  constructor <;> rw [A.Z_eq t ht] <;> assumption

end Adapted

end Principal
end Developable
end Moving
end Heat.Flows
