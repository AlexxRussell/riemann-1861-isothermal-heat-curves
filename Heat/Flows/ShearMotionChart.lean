module

public import Heat.Flows.ShearActionSphere
public import Heat.Flows.LocalMotionAxis
public import Heat.Flows.LocalMotionSystem
public import Heat.Flows.LocalMotionFrame
public import Heat.Flows.TranslationSpeedClassification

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
variable (R : Motion) (h : LineChart B r s A vertical W V)

include h in
lemma rotate :
    LineChart (R.act ⁻¹' B) (r ∘ R.act) (s ∘ R.act) A vertical W V := by
  have hc := Vertical.chart h
  refine ⟨h.dom.preimage R.cont,fun x hx => (h.first _ hx).comp (R.analytic x),
    fun x hx => (h.second _ hx).comp (R.analytic x),(R.chart hc).reg,?_,?_⟩
  · intro x hx
    have hp : pair (r ∘ R.act) (s ∘ R.act) x = pair r s (R.act x) := rfl
    obtain ⟨t,ht,hu⟩ := h.image _ hx
    refine ⟨t,?_,?_⟩
    · rw [hp,← ht]
      simp only [gram,R.grad_at (h.first _ hx).differentiableAt,
        R.grad_at (h.second _ hx).differentiableAt,R.scalar]
    rw [hp,← hu,drift,drift,pair,pair,R.lap_at (h.first _ hx),R.lap_at (h.second _ hx)]
  intro U hU hO x hx
  have ho := hO.preimage R.rev.cont
  have hy : R.act x ∈ R.rev.act ⁻¹' U := by rwa [mem_preimage,R.rev_act]
  have he := R.arc_rank (hc.restrict ho (R.back_subset hU)) hy
  rw [R.preimage_back] at he
  exact he.trans (h.varies _ (R.back_subset hU) ho _ hy)

end Directed

end Spatial
end Moving
end Heat.Flows
