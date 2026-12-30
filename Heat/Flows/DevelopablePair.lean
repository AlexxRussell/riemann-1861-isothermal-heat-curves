module

public import Heat.Flows.DevelopableCurvature

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed


namespace Developable

structure Pair (F : Plane K) (N : Derivation ℤ K K) (w x y : K) : Prop where
  one : Z F N w x = 0
  two : Z F N w y = 0
  rank : F.P x*F.L y ≠ F.P y*F.L x

variable {F : Plane K} {N : Derivation ℤ K K} {w x y : K}

lemma Pair.solve (h : Pair F N w x y) {a b : K}
    (e : ∀ f, Z F N w f = 0 → a*F.V f+b*F.P f = 0) : a = 0 ∧ b = 0 := by
  have hx := e x h.one
  have hy := e y h.two
  rw [F.v] at hx hy
  have hn := sub_ne_zero.mpr h.rank
  constructor
  · apply mul_left_cancel₀ hn
    linear_combination F.P x*hy - F.P y*hx
  apply mul_left_cancel₀ hn
  linear_combination (F.s*F.P y+F.L y)*hx - (F.s*F.P x+F.L x)*hy

lemma vertical {x : K} (hx : Z F N w x = 0) : N x = -w*F.V x := by
  rw [z] at hx
  linear_combination hx

end Developable
end Moving
end Heat.Flows
