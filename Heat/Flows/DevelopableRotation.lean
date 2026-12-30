module

public import Heat.Flows.DevelopableFlat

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

lemma rotation [CharZero K] : o = 0 := by
  have he := congrArg (Z F N w) H.lp_eq
  simp only [H.stableL _ H.zp,map_sub,Derivation.leibniz,smul_eq_mul,H.zo,H.zl,H.zq,H.zp] at he
  apply mul_left_cancel₀ (mul_ne_zero (two_ne_zero : (2:K) ≠ 0)
    (mul_ne_zero H.wn (mul_ne_zero H.nz H.varying)))
  linear_combination -he

lemma lp_law [CharZero K] : F.L F.p = -F.q*F.p := by rw [H.lp_eq,H.rotation]; ring

lemma lq [CharZero K] : F.L F.q = -F.q^2 := by
  have hb := H.straight
  have ho := H.rotation
  subst b o
  have m := H.metric
  have he := spin F.L N F.P F.L N _ _ _ H.lnb E.d E.t
  simp [H.ll,H.ln,H.nl,H.nn,H.pl,dotProduct_add,smul_dotProduct,dotProduct_smul,
    m.rt,m.tt] at he
  linear_combination he

end Axes

end Developable
end Moving
end Heat.Flows
