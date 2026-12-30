module

public import Heat.Flows.SixReduction

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Six
open Bivariate Thermal FiniteHeat
open scoped ContDiff

variable {p : Labels} {F : Labels → ℝ}

namespace Pencil
variable (m : Pencil) {f : germs p}

variable {B : Set Point} {a b u : Scalar} {x : Point}


theorem necessary (h : m.Chart B a b) (hx : x ∈ B)
    (ha : AnalyticAt ℝ u x) (h₀ : basicOnArcs a b B u)
    (h₁ : basicOnArcs a b B (laplacian u))
    (h₂ : basicOnArcs a b B (laplacian (laplacian u))) :
    ∃ F : Labels → ℝ, ∃ hf : AnalyticAt ℝ F (pair a b x),
      u =ᶠ[𝓝 x] F ∘ pair a b ∧ m.allowed (Bivariate.atPoint hf) := by
  obtain ⟨F,hf,he⟩ := analytic_factor h.dom hx (h.first _ hx) (h.second _ hx) (h.reg _ hx) ha h₀
  obtain ⟨ht,hl⟩ := h.reduce_germ hx hf he h₁
  have hg := h.reduce_germ hx (m.reduce_analytic hf) hl h₂
  refine ⟨F,hf,he,m.consequence ((m.constraint_eq hf).mpr ht) ?_⟩
  rw [←m.reduce_eq]
  exact (m.constraint_eq (m.reduce_analytic hf)).mpr hg.1

lemma pair_analytic (h : m.Chart B a b) (hx : x ∈ B) : AnalyticAt ℝ (pair a b) x := by
  apply analyticAt_pi_iff.mpr
  intro i
  fin_cases i
  · exact h.first _ hx
  exact h.second _ hx

/-- The arcwise constraint on just three successive iterates already
forces a single global polynomial on the entire connected domain. -/
theorem polynomial (hr : m.regular) (h : m.Chart B a b) (hc : IsPreconnected B) (hx : x ∈ B)
    (ha : AnalyticOnNhd ℝ u B) (h₀ : basicOnArcs a b B u)
    (h₁ : basicOnArcs a b B (laplacian u))
    (h₂ : basicOnArcs a b B (laplacian (laplacian u))) :
    ∃ v : Coeff 6, EqOn u (m.poly v ∘ pair a b) B := by
  obtain ⟨F,hf,he,hg⟩ := m.necessary h hx (ha x hx) h₀ h₁ h₂
  obtain ⟨v,hv⟩ := (m.classification hr).mp hg
  rw [←m.germ,Bivariate.eq_iff] at hv
  have hh := m.pair_analytic h hx
  exact ⟨v,ha.eqOn_of_preconnected_of_eventuallyEq
    (fun _ hy => (m.analytic v _).comp (m.pair_analytic h hy)) hc hx
      (he.trans (hv.symm.comp_tendsto hh.continuousAt))⟩

end Pencil
end Six
end Heat.Flows
