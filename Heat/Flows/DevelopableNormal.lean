module

public import Heat.Flows.DevelopableDilation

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

def Plane.t₀ (F : Plane K) := (F.P F.p+F.p^2-F.a*F.q)/F.l

namespace Axes
variable {U : Space K} {E : Triad K} {F : Plane K} {N : Derivation ℤ K K}
  {w b o x y : K} (H : Axes U E F N w b o)
include H

lemma nw : N w = F.t₀+F.t₁*w^2 := by
  have he := H.bend
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,vertical H.zl] at he
  apply mul_left_cancel₀ H.nz
  rw [Plane.t₀,Plane.t₁,mul_add,mul_div_cancel₀ _ H.nz,← mul_assoc F.l (_+_),mul_add,
    mul_div_cancel₀ _ H.nz]
  linear_combination he

omit [CharZero K] in
lemma zv {f : K} (hf : Z F N w f = 0) : Z F N w (F.V f) = 0 := by
  rw [F.v,map_add,Derivation.leibniz,H.zs,H.stableP _ hf,H.stableL _ hf]
  simp

omit [CharZero K] in
lemma zt₀ : Z F N w F.t₀ = 0 := by
  simp [Plane.t₀,Derivation.leibniz_div,Derivation.leibniz,H.za,H.zp,H.zq,H.zl,H.stableP _ H.zp]

omit [CharZero K] in
lemma zt₁ : Z F N w F.t₁ = 0 := by
  simp [Plane.t₁,Derivation.leibniz_div,H.zl,H.zv H.zl]

lemma separate {f g : K} (hf : Z F N w f = 0) (hg : Z F N w g = 0) (he : f+g*w^2 = 0) :
    g = 0 := by
  have hd := congrArg (Z F N w) he
  rw [map_add,Derivation.leibniz,smul_eq_mul,smul_eq_mul,d_sq,hf,hg,map_zero] at hd
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero H.wn) H.varying)
  linear_combination hd

end Axes

end Developable
end Moving
end Heat.Flows
