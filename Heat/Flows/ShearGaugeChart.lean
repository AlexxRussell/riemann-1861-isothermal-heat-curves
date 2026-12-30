module

public import Heat.Flows.ShearGaugeRank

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

theorem axial : TranslationODE.Spatial.Axial B (F ∘ r) (invariant r s F G) := by
  refine ⟨h.dom,fun _ hx => H.comp hx (h.first _ hx),fun _ => h.analytic H L,
    (h.chart H L).reg,fun _ hx => H.axis hx (h.first _ hx) (h.first_velocity _ hx),
    fun _ => h.fixed H L,(same H L).basic (h.speed_on_arcs H),?_,
    (same H L).basic (h.drift H),fun _ hs hu _ => h.rank H L hs hu⟩
  apply (same H L).basic
  intro p hp x hx y hy
  change gradient (F ∘ r) x ⬝ᵥ gradient (invariant r s F G) x =
    gradient (F ∘ r) y ⬝ᵥ gradient (invariant r s F G) y
  rw [h.mixed H L (on_arc hx).1,h.mixed H L (on_arc hy).1,h.speed_on_arcs H _ hp _ hx _ hy]

end Directed
end Spatial
end Moving
end Heat.Flows
