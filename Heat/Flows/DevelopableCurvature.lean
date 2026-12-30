module

public import Heat.Flows.DevelopableRotation

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed


namespace Developable

variable [CharZero K]

namespace Axes
variable {U : Space K} {E : Triad K} {F : Plane K} {N : Derivation ℤ K K}
  {w b o x y : K} (H : Axes U E F N w b o)
include H

lemma va : F.V F.a = -F.l*(F.a+F.q) := by
  have hb := H.straight
  have ho := H.rotation
  subst b o
  have m := H.metric
  have he := spin F.P N F.P F.L N _ _ _ H.pnb E.r E.d
  simp [H.pp,H.pl,H.np,H.nl,H.lp,add_dotProduct,smul_dotProduct,dotProduct_smul,
    m.dd,m.dt,m.tr,m.td,m.tt] at he
  have hi := H.za
  rw [z] at hi
  apply mul_left_cancel₀ H.wn
  linear_combination he + hi

lemma pq : F.P F.q = -F.p*(F.a+F.q) := by
  have hb := H.straight
  have ho := H.rotation
  subst b o
  have m := H.metric
  have he := spin F.P N F.P F.L N _ _ _ H.pnb E.d E.t
  simp [H.pl,H.pn,H.nl,H.nn,H.ll,dotProduct_add,smul_dotProduct,dotProduct_smul,
    m.rr,m.rd,m.rt,m.tr,m.tt] at he
  linear_combination he

lemma bend : N (F.l*w) = F.P F.p+F.p^2-F.a*F.q+F.l^2*w^2 := by
  have hb := H.straight
  have ho := H.rotation
  subst b o
  have m := H.metric
  have he := spin F.P N F.P F.L N _ _ _ H.pnb E.r E.t
  simp [H.pp,H.pn,H.np,H.nn,H.lp,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,
    m.dr,m.dd,m.dt,m.tr,m.td,m.tt] at he
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  linear_combination -he

end Axes

end Developable
end Moving
end Heat.Flows
