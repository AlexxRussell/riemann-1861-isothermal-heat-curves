module

public import Heat.Flows.DevelopableBrackets

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed


namespace Developable

namespace Axes
variable {U : Space K} {E : Triad K} {F : Plane K} {N : Derivation ℤ K K}
  {w b o x y : K} (H : Axes U E F N w b o)
include H

lemma straight : b = 0 := by
  have m := H.metric
  have he := spin F.L F.P F.P F.L N _ _ _ H.lpb E.d E.t
  simp [H.ll,H.ln,H.pl,H.pn,H.nl,add_dotProduct,smul_dotProduct,dotProduct_smul,
    m.rr,m.rt,m.tt] at he
  exact he.resolve_left (not_or.mpr ⟨H.nz,H.wn⟩)

lemma bracket : ∀ x, F.L (F.P x)-F.P (F.L x) = F.a*F.P x := by
  intro x
  rw [H.lpb,H.straight]
  ring

lemma la : F.L F.a = F.a^2 := by
  have hb := H.straight
  subst b
  have m := H.metric
  have he := spin F.L F.P F.P F.L N _ _ _ H.lpb E.r E.d
  simp [H.lp,H.ll,H.pp,H.pl,H.np,add_dotProduct,smul_dotProduct,dotProduct_smul,
    m.dd,m.td] at he
  linear_combination he

lemma lw : F.L (F.l*w) = F.a*(F.l*w) := by
  have hb := H.straight
  subst b
  have m := H.metric
  have he := spin F.L F.P F.P F.L N _ _ _ H.lpb E.r E.t
  simp [H.lp,H.ln,H.pp,H.pn,H.np,add_dotProduct,smul_dotProduct,dotProduct_smul,
    m.dt,m.tt] at he
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  linear_combination he

lemma lp_eq : F.L F.p = o*w*(F.l*w)-F.q*F.p := by
  have hb := H.straight
  subst b
  have m := H.metric
  have he := spin F.L N F.P F.L N _ _ _ H.lnb E.r E.t
  simp [H.lp,H.ln,H.np,H.nn,H.pp,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,
    m.dt,m.tt] at he
  linear_combination he

end Axes

end Developable
end Moving
end Heat.Flows
