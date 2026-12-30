module

public import Heat.Flows.ShearMotionParallel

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
lemma common (hc : IsPreconnected B) (hv : Projects B r s v) :
    ∃ x ∈ B, D v r x ≠ 0 ∧ D v s x ≠ 0 := by
  obtain ⟨x,hx,hn⟩ := hv.first
  by_contra! he
  have hz : D v s =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [h.dom.eventually_mem hx,
      (anaD (h.first _ hx) v).continuousAt.eventually_ne hn] with y hy hy'
    exact he _ hy hy'
  have hs : AnalyticOnNhd ℝ (D v s) B := fun _ hy => anaD (h.second _ hy) v
  obtain ⟨y,hy,hn⟩ := hv.second
  exact hn (hs.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hc hx hz hy)

end Directed

end Spatial
end Moving
end Heat.Flows
