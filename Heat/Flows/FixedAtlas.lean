module

public import Heat.Flows.FixedPatch

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Fixed
open Snapshot Heat.Helmholtz Quadratic Thermal FiniteHeat

variable {B : Set Point} {I : Set ℝ} {a b : Scalar} {p d : Point} {u : ℝ → Scalar}
    {E : Point → Point → Prop} {t s : ℝ}

variable {e e' : OpenPartialHomeomorph Labels Labels} {z : Labels}

/-- Every analytic function constant on fibres has analytic expressions
in each chart, even if the original labels are only twice differentiable. -/
theorem Patch.profile (he : Patch B a b I e) (h : Chart B a b) (hi : IsOpen I)
    {F : Labels → ℝ} (hF : AnalyticOnNhd ℝ (F ∘ pair a b) B) :
    AnalyticOnNhd ℝ (F ∘ e.symm) e.target := by
  obtain ⟨f,g,hf,hg,heq,hr⟩ := he
  intro y hy
  obtain ⟨x,hx,hx',hr'⟩ := hr _ (e.map_target hy)
  have hxy : pair f g x = y := by rw [←heq _ hx,hx',e.right_inv hy]
  obtain ⟨σ,hσ,ha,hq⟩ := analytic_section ((hf.facts h.dom hi).1 _ hx)
    ((hg.facts h.dom hi).1 _ hx) hr'
  rw [hxy] at hσ ha hq
  have hm : σ y ∈ B := hσ.symm ▸ hx
  have hs : ContinuousAt (pair a b ∘ σ) y := (pair_continuous (h.left _ hm).continuousAt
    (h.right _ hm).continuousAt).comp ha.continuousAt
  have hn : (pair a b ∘ σ) y ∈ e.source := by
    rw [Function.comp_apply,hσ,hx']
    exact e.map_target hy
  apply ((hF _ hm).comp ha).congr
  filter_upwards [hq,ha.continuousAt.eventually (h.dom.mem_nhds hm),
    hs.eventually (e.open_source.mem_nhds hn)] with w hw hw' hn'
  change pair a b (σ w) ∈ e.source at hn'
  exact congrArg F ((e.left_inv hn').symm.trans (congrArg e.symm ((heq _ hw').trans hw)))

/-- The full collection of snapshot charts is compatible. -/
theorem transition (he : Patch B a b I e) (he' : Patch B a b I e') (h : Chart B a b)
    (hi : IsOpen I) : AnalyticOnNhd ℝ (e' ∘ e.symm) e.target := by
  obtain ⟨f,g,hf,hg,hfg,_⟩ := he'
  intro z hz
  apply analyticAt_pi_iff.mpr
  intro i
  have hh : AnalyticOnNhd ℝ ((fun y => e' y i) ∘ pair a b) B := by
    intro x hx
    have H : AnalyticAt ℝ (fun x => pair f g x i) x := by
      fin_cases i
      · exact (hf.facts h.dom hi).1 _ hx
      · exact (hg.facts h.dom hi).1 _ hx
    exact H.congr ((h.dom.eventually_mem hx).mono fun _ hw => (congrFun (hfg _ hw) i).symm)
  exact he.profile h hi hh _ hz

theorem snapshot_expression (he : Patch B a b I e) (h : Chart B a b) (hi : IsOpen I)
    (hu : solves B (fibres a b) I u) (ht : t ∈ I) :
    ∃ F : Labels → ℝ, AnalyticOnNhd ℝ F e.target ∧
      ∀ p ∈ B, pair a b p ∈ e.source → u t p = F (e (pair a b p)) := by
  obtain ⟨F,_,hF⟩ := global_profile h.dom h.left h.right h.reg
    (fun _ hx => (hu.1.heat t ht _ hx).1) (hu.2 t ht)
  have ha : AnalyticOnNhd ℝ (F ∘ pair a b) B := fun x hx =>
    (hu.1.spatial_analytic h.dom hi t ht x hx).congr ((h.dom.eventually_mem hx).mono hF)
  exact ⟨_,he.profile h hi ha,fun p hp hz => by rw [Function.comp_apply,e.left_inv hz,hF p hp]⟩

end Fixed
end Heat.Flows
