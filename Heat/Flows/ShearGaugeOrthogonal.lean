module

public import Heat.Flows.ShearGaugeLabels

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed

namespace Spatial
open Heat.Helmholtz FiniteHeat
open Heat.Helmholtz.Null (germ germ_eq germ_ne germ_zero germ_add germ_mul Frac)
variable {o : Point} {r s f g q c : Scalar} {B U : Set Point} {I : Set ℝ} {u : ℝ → Scalar}

open Transnormal Quadratic
variable {A : Labels → Point} {W V : Labels → Labels} {v : Point}
  {a b : ℝ → ℝ} {x y p : Point} {ρ : ℝ}

namespace Directed
variable {F G : ℝ → ℝ} {J : Set ℝ} {t k : ℝ}

variable (h : Directed B r s A W V a b)
    (H : Clock a F (r '' B)) (L : Clock b G (s '' B))
include h H L

lemma mixed (hx : x ∈ B) :
    gradient (F ∘ r) x ⬝ᵥ gradient (invariant r s F G) x = -speed (F ∘ r) x := by
  rw [h.gradient_invariant H L hx,dotProduct_sub]
  have he : gradient (F ∘ r) x ⬝ᵥ gradient (G ∘ s) x = 0 := by
    rw [H.gradient_eq hx (h.first _ hx),L.gradient_eq hx (h.second _ hx),
      smul_dotProduct,dotProduct_smul,h.perpendicular _ hx,smul_zero,smul_zero]
  rw [he,zero_sub]
  rfl

omit H L in
lemma radial_speed : basicOnArcs r s B (speed r) := by
  intro p hp x hx y hy
  have hf : speed r x = speed r y := by
    change gram r s x 0 = gram r s y 0
    rw [(Vertical.line h.toLineChart (on_arc hx).1).1,
      (Vertical.line h.toLineChart (on_arc hy).1).1,
      pair_eq_iff.mpr (on_arc hx).2,pair_eq_iff.mpr (on_arc hy).2]
    simp [Split.last]
  exact hf

omit L in
lemma speed_on_arcs : basicOnArcs r s B (speed (F ∘ r)) := by
  intro p hp x hx y hy
  have he := (on_arc hx).2.1.trans (on_arc hy).2.1.symm
  have hf := h.radial_speed p hp x hx y hy
  rw [H.metric (on_arc hx).1 (h.first _ (on_arc hx).1),
    H.metric (on_arc hy).1 (h.first _ (on_arc hy).1),he,hf]

end Directed
end Spatial
end Moving
end Heat.Flows
