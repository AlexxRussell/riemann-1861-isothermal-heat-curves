module

public import Heat.Flows.DevelopableNormal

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

variable (J : Pair F N w x y)
include J

lemma pt : F.P F.t₁ = F.V F.p+F.l*F.p := by
  have he := H.pnb w
  rw [H.nw,H.pw J,H.rotation,map_add,Derivation.leibniz,smul_eq_mul,smul_eq_mul,d_sq,
    H.pw J,Derivation.leibniz,smul_eq_mul,smul_eq_mul,H.nw,map_neg,vertical H.zp] at he
  apply sub_eq_zero.mp
  apply H.separate (f := F.P F.t₀+2*F.p*F.t₀)
  · simp [H.stableP _ H.zt₀,H.zp,H.zt₀,Derivation.leibniz,d_two]
  · simp [H.stableP _ H.zt₁,H.zv H.zp,H.zl,H.zp,Derivation.leibniz]
  linear_combination he

lemma lt : F.L F.t₁ = F.V F.q := by
  have he := H.lnb w
  rw [H.nw,H.lw_rate J,H.rotation,map_add,Derivation.leibniz,smul_eq_mul,smul_eq_mul,d_sq,
    H.lw_rate J,Derivation.leibniz,smul_eq_mul,smul_eq_mul,H.nw,map_neg,vertical H.zq] at he
  apply sub_eq_zero.mp
  apply H.separate (f := F.L F.t₀+2*F.q*F.t₀)
  · simp [H.stableL _ H.zt₀,H.zq,H.zt₀,Derivation.leibniz,d_two]
  · simp [H.stableL _ H.zt₁,H.zv H.zq]
  linear_combination he

end Axes

end Developable
end Moving
end Heat.Flows
