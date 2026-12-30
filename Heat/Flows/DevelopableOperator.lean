module

public import Heat.Flows.DevelopableTrace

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

lemma vδ (f : K) : F.l*F.δ f = F.V f := by
  rw [F.δ_apply,mul_inv_cancel_left₀ H.nz]

lemma acceleration (f : K) :
    F.V (F.V f)+(F.l-F.t₁)*F.V f = F.l^2*F.δ (F.δ f) := by
  rw [← H.vδ f,Derivation.leibniz,smul_eq_mul,smul_eq_mul,← H.vδ (F.δ f)]
  have hi : F.t₁*F.l = F.l^2+F.V F.l := by
    rw [Plane.t₁,add_mul,div_mul_cancel₀ _ H.nz,sq]
  linear_combination -F.δ f*hi

lemma laplacian [CharZero K] (hx : Z F N w x = 0) :
    U.lap x = F.lap F.t₀ x+F.l^2*F.δ (F.δ x)*w^2 := by
  rw [H.trace,vertical hx,Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_neg,H.nw,
    vertical (H.zv hx),Plane.lap]
  linear_combination w^2*H.acceleration x

lemma zd (hx : Z F N w x = 0) : Z F N w (F.δ x) = 0 := by
  simp [F.δ_apply,Derivation.leibniz,Derivation.leibniz_inv,H.zl,H.zv hx]

lemma zl_base (hx : Z F N w x = 0) : Z F N w (F.lap F.t₀ x) = 0 := by
  simp [Plane.lap,Derivation.leibniz,H.stableP _ hx,H.stableP _ (H.stableP _ hx),
    H.stableL _ hx,H.stableL _ (H.stableL _ hx),H.za,H.zp,H.zq,H.zt₀,H.zv hx]

end Axes

end Developable
end Moving
end Heat.Flows
