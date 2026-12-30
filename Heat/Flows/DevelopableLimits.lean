module

public import Heat.Flows.DevelopableRegular

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed


namespace Developable

variable {T δ : Derivation ℤ K K} {z x y a b c d e f u v : K}

namespace Regular
variable [CharZero K]

lemma nonzero (hz : T z = 1) (h : Regular T z x a) (ha : a ≠ 0) : x ≠ 0 := by
  obtain ⟨u,b,hb,hn,hu⟩ := h
  intro h₀
  exact mul_ne_zero ha hn (hu.vanish hz (by rw [h₀,zero_mul]))

lemma inv (hz : T z = 1) (h : Regular T z x a) (ha : a ≠ 0) : Regular T z x⁻¹ a⁻¹ := by
  have hx := h.nonzero hz ha
  obtain ⟨u,b,hb,hn,hu⟩ := h
  refine ⟨x*u,a*b,hu,mul_ne_zero ha hn,?_⟩
  rw [inv_mul_cancel_left₀ hx,inv_mul_cancel_left₀ ha]
  exact hb

lemma div (hz : T z = 1) (h : Regular T z x a) (g : Regular T z y b) (hb : b ≠ 0) :
    Regular T z (x/y) (a/b) := by
  simpa only [div_eq_mul_inv] using h.mul (g.inv hz hb)

end Regular

/-- An Euler derivation at a simple zero. Variations of ground-field
coefficients vanish at zero. -/
structure Euler (T δ : Derivation ℤ K K) (z : K) : Prop where
  unit : T z = 1
  radial : δ z = z
  coeff : ∀ x, T x = 0 → Regular T z (δ x) 0

end Developable
end Moving
end Heat.Flows
