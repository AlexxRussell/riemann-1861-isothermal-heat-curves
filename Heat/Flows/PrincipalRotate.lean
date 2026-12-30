module

public import Heat.Flows.PrincipalLinear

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

variable {E : Triad K} {X Y : Derivation ℤ K K}
  {a b c d f g s t u v : K}

lemma Angles.rotate [CharZero K] (h : Angles E X a b c) (m : Metric E 1 1)
    (ht : t^2*(1+s^2) = 1) :
    Angles (turn E s t) X (a+t^2*X s) (t*(b+s*c)) (t*(c-s*b)) := by
  constructor
  · simp only [turn,act_smul,act_add,smul_dotProduct,add_dotProduct,dotProduct_smul,
      dotProduct_add,m.rr,m.rd,m.dr,m.dd,h.rd,skew X m.dr,unit X m.rr,
      unit X (m.dd.trans inv_one),smul_eq_mul,inv_one]
    linear_combination a*ht
  · simp only [turn,act_smul,act_add,smul_dotProduct,add_dotProduct,m.rt,m.dt,h.rt,h.dt,
      smul_eq_mul]
    ring
  · simp only [turn,act_smul,act_add,smul_dotProduct,add_dotProduct,m.rt,m.dt,h.rt,h.dt,
      smul_eq_mul]
    ring

end Principal
end Developable
end Moving
end Heat.Flows
