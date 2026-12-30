module

public import Heat.Flows.PrincipalAngles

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

/-- Rotation in the tangent plane. We choose the scale t with
t²(1+s²)=1, avoiding a choice of sign for the square root. -/
def turn (E : Triad K) (s t : K) : Triad K where
  r := t • (E.r+s • E.d)
  d := t • (E.d+(-s) • E.r)
  t := E.t

lemma metric (m : Metric E 1 1) (ht : t^2*(1+s^2) = 1) : Metric (turn E s t) 1 1 := by
  refine ⟨one_ne_zero,one_ne_zero,?_,?_,m.tt,?_,?_,?_⟩
  · simp [turn,smul_dotProduct,dotProduct_smul,dotProduct_add,add_dotProduct,
      m.rr,m.rd,m.dr,m.dd]
    linear_combination ht
  · simp [turn,smul_dotProduct,dotProduct_smul,dotProduct_add,add_dotProduct,
      m.rr,m.rd,m.dr,m.dd]
    linear_combination ht
  · simp [turn,smul_dotProduct,dotProduct_smul,dotProduct_add,add_dotProduct,
      m.rr,m.rd,m.dr,m.dd]
    ring
  · simp [turn,smul_dotProduct,add_dotProduct,m.rt,m.dt]
  · simp [turn,smul_dotProduct,add_dotProduct,m.rt,m.dt]

end Principal
end Developable
end Moving
end Heat.Flows
