module

public import Heat.Flows.TranslationPlaneExtend

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace TranslationODE
open Speed

variable {K : Type*} [Field K]
variable {r a b f g : K}

namespace Spatial
open Heat.Helmholtz FiniteHeat
open Heat.Helmholtz.Null (Frac germ germ_zero germ_eq)
open Moving.Spatial (space)
variable {B U : Set Point} {r s f g : Scalar} {o x : Point} {I : Set ℝ} {u : ℝ → Scalar}

def Third (B : Set Point) (r s : Scalar) (c d : ℝ) :=
  (∀ y ∈ B, laplacian r y = 0) ∧ (∀ y ∈ B, laplacian s y = 0) ∧
  ∀ y ∈ B, gradient r y ⬝ᵥ gradient s y = exp (s y)^2*(c*s y+d)

def Fourth (B : Set Point) (r s : Scalar) (k : ℝ) :=
  (∀ y ∈ B, laplacian r y = k * exp (s y)^2) ∧
  (∀ y ∈ B, laplacian s y = k^2 * exp (s y)^2) ∧
  ∀ y ∈ B, gradient r y ⬝ᵥ gradient s y = k * exp (s y)^2

namespace Adapted
variable (h : Adapted B r s)
include h

/-- Global rigidity of translation-adapted labels on a connected
domain. The constants are the same for the entire spatial domain. -/
theorem alternatives (H : Snapshot.System B I r s u) (hi : IsPreconnected I) (hx : o ∈ B) :
    (∃ c d : ℝ, c ≠ 0 ∧ Third B r s c d) ∨ (∃ k : ℝ, k ≠ 0 ∧ Fourth B r s k) := by
  obtain ⟨c,hc,he⟩ := h.germs H hi hx
  rcases he with ⟨d,ha,hb,hh⟩|⟨ha,hb,hh⟩
  · exact Or.inl ⟨c,d,hc,lap_zero H.conn hx h.first ha,lap_zero H.conn hx h.second hb,
      mix_eq H.conn hx h.first h.second c d hh⟩
  refine Or.inr ⟨-c,neg_ne_zero.mpr hc,lap_scaled H.conn hx h.first h.second (-c)
    (by rw [map_neg]; exact ha),lap_scaled H.conn hx h.second h.second ((-c)^2)
    (by rw [map_pow,map_neg,neg_sq]; exact hb),?_⟩
  have hm := mix_eq H.conn hx h.first h.second 0 (-c) (by
    rw [map_zero,zero_mul,zero_add,map_neg,mul_comm]; exact hh)
  intro y hy
  rw [hm _ hy,zero_mul,zero_add,mul_comm]

end Adapted
end Spatial

end TranslationODE
end Heat.Flows
