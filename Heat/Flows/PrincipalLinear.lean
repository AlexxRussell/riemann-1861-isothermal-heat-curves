module

public import Heat.Flows.PrincipalChange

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

lemma walk_add (U : Space K) (r d : Vec K) :
    U.walk (r+d) = U.walk r+U.walk d := by
  ext x
  change U.walk (r+d) x = U.walk r x+U.walk d x
  simp only [U.walk_apply,add_dotProduct]

lemma walk_smul (U : Space K) (u : K) (r : Vec K) :
    U.walk (u • r) = u • U.walk r := by
  ext x
  change U.walk (u • r) x = u*U.walk r x
  simp only [U.walk_apply,smul_dotProduct,smul_eq_mul]

lemma act_sum (X Y : Derivation ℤ K K) (r : Vec K) :
    act (X+Y) r = act X r+act Y r := rfl

lemma act_scale (u : K) (X : Derivation ℤ K K) (r : Vec K) :
    act (u • X) r = u • act X r := rfl

namespace Angles

lemma add (h : Angles E X a b c) (k : Angles E Y d f g) :
    Angles E (X+Y) (a+d) (b+f) (c+g) := by
  constructor <;> simp only [act_sum,add_dotProduct,h.rd,k.rd,h.rt,k.rt,h.dt,k.dt]

lemma smul (h : Angles E X a b c) (u : K) :
    Angles E (u • X) (u*a) (u*b) (u*c) := by
  constructor <;> simp only [act_scale,smul_dotProduct,smul_eq_mul,h.rd,h.rt,h.dt]

end Angles

end Principal
end Developable
end Moving
end Heat.Flows
