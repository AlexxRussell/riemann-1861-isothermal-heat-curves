module

public import Heat.Flows.DevelopableOperator

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed


namespace Developable

/-- Three successive spatial jets of a snapshot descend to the base. -/
structure HeatJet (U : Space K) (F : Plane K) (N : Derivation ℤ K K) (w x : K) : Prop where
  value : Z F N w x = 0
  first : Z F N w (U.lap x) = 0
  second : Z F N w (U.lap (U.lap x)) = 0

variable [CharZero K]

namespace Axes
variable {U : Space K} {E : Triad K} {F : Plane K} {N : Derivation ℤ K K}
  {w b o x y : K} (H : Axes U E F N w b o)
include H

lemma affine (hx : Z F N w x = 0) (hl : Z F N w (U.lap x) = 0) :
    F.δ (F.δ x) = 0 ∧ U.lap x = F.lap F.t₀ x := by
  have he : (F.lap F.t₀ x-U.lap x)+F.l^2*F.δ (F.δ x)*w^2 = 0 := by
    linear_combination -H.laplacian hx
  have h₁ := H.separate (by rw [map_sub,H.zl_base hx,hl,sub_zero] : Z F N w
      (F.lap F.t₀ x-U.lap x) = 0)
    (by simp [Derivation.leibniz,H.zl,H.zd (H.zd hx)] :
      Z F N w (F.l^2*F.δ (F.δ x)) = 0) he
  exact ⟨(mul_eq_zero.mp h₁).resolve_left (pow_ne_zero _ H.nz),
    by rw [H.laplacian hx,h₁,zero_mul,add_zero]⟩

lemma heat (hx : HeatJet U F N w x) :
    F.δ (F.δ x) = 0 ∧ F.δ (F.δ (F.lap F.t₀ x)) = 0 := by
  obtain ⟨h₁,h₂⟩ := H.affine hx.value hx.first
  exact ⟨h₁,h₂ ▸ (H.affine hx.first hx.second).1⟩

end Axes

end Developable
end Moving
end Heat.Flows
