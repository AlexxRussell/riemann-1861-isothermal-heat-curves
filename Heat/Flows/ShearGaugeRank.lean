module

public import Heat.Flows.ShearGaugeOrthogonal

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

omit L in
lemma drift : basicOnArcs r s B (laplacian (F ∘ r)) := by
  intro p hp x hx y hy
  have hg := (on_arc hx).2.1.trans (on_arc hy).2.1.symm
  have he := h.radial_speed p hp x hx y hy
  have hl : laplacian r x = laplacian r y := by
    rw [Vertical.radial_laplacian h.toLineChart h.perpendicular (on_arc hx).1,
      Vertical.radial_laplacian h.toLineChart h.perpendicular (on_arc hy).1,
      pair_eq_iff.mpr (on_arc hx).2,pair_eq_iff.mpr (on_arc hy).2]
  rw [H.lap (on_arc hx).1 (h.first _ (on_arc hx).1),
    H.lap (on_arc hy).1 (h.first _ (on_arc hy).1),hg,hl,he]

lemma rank (hs : U ⊆ B) (hu : IsOpen U) (hx : x ∈ U) :
    arcRank (F ∘ r) (invariant r s F G) U x = 2 := by
  have he := ((same H L).restrict hs).ranks ((Vertical.chart h.toLineChart).restrict hu hs)
    ((h.chart H L).restrict hu hs) hx
  exact he.1.symm.trans (h.varies U hs hu _ hx)

end Directed
end Spatial
end Moving
end Heat.Flows
