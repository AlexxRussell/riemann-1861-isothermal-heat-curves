module

public import Heat.Flows.HeatCutoff
public import Heat.Flows.CoverGlobal

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


variable {B : Set Point} {I : Set ℝ} {u : ℝ → Scalar}

/-- Joint C¹ regularity plus the spatial slice equation suffices. -/
theorem CaloricOn.classical (h : CaloricOn B I u) (ho : IsOpen B) (hi : IsOpen I)
    (hc : ∀ t ∈ I, ∀ x ∈ B, ContDiffAt ℝ 1 (Function.uncurry u) (t,x)) :
    ClassicalOn B I u := by
  let F := Function.uncurry u
  have hd (z : ℝ × Point) (hz : z ∈ I ×ˢ B) :
      DifferentiableAt ℝ F z := (hc _ hz.1 _ hz.2).differentiableAt (by decide)
  have hf (z : ℝ × Point) (hz : z ∈ I ×ˢ B) (v : ℝ × Point) :
      ContinuousAt (fun z => fderiv ℝ F z v) z :=
    ((hc _ hz.1 _ hz.2).continuousAt_fderiv (by decide)).clm_apply continuousAt_const
  refine ⟨h,fun t ht x hx => (hc t ht x hx).continuousAt,?_,?_⟩
  · intro t ht x hx i
    apply (hf (t,x) ⟨ht,hx⟩ (0,Pi.single i 1)).congr
    filter_upwards [(hi.prod ho).mem_nhds (show (t,x) ∈ I ×ˢ B from ⟨ht,hx⟩)] with z hz
    have hy := (hasDerivAt_const (z.2 i) z.1).prodMk (hasDerivAt_update z.2 i (z.2 i))
    have hdz : HasFDerivAt F (fderiv ℝ F z) (z.1,Function.update z.2 i (z.2 i)) := by
      rw [Function.update_eq_self]
      exact (hd z hz).hasFDerivAt
    have hd' := hdz.comp_hasDerivAt (z.2 i) hy
    simpa only [Function.update_eq_self,coordinate,F,Function.uncurry,Function.comp_def]
      using hd'.deriv.symm
  intro t ht x hx
  apply (hf (t,x) ⟨ht,hx⟩ (1,0)).congr
  filter_upwards [(hi.prod ho).mem_nhds (show (t,x) ∈ I ×ˢ B from ⟨ht,hx⟩)] with z hz
  have hy := (hasDerivAt_id' z.1).prodMk (hasDerivAt_const z.1 z.2)
  have hd' := (hd z hz).hasFDerivAt.comp_hasDerivAt z.1 hy
  exact hd'.unique (h _ hz.1 _ hz.2).2

lemma Caloric.classical (h : Caloric u) (hc : ContDiff ℝ 2 (Function.uncurry u))
    (ho : IsOpen B) (hi : IsOpen I) : ClassicalOn B I u :=
  (h.onSet B I).classical ho hi fun _ _ _ _ => (hc.of_le (by decide)).contDiffAt

namespace Cover
open Quadratic

theorem classical_classification (hi : IsOpen I) (hc : IsPreconnected I) (hn : I.Nonempty) :
    ClassicalOn domain I u ∧ (∀ s ∈ I, basicOnFibres a b domain (u s)) ↔
    ∃ d c : ℝ, ∀ t ∈ I, ∀ x ∈ domain, u t x = d*p x+c := by
  constructor
  · rintro ⟨hu,hb⟩
    exact (classification hi hc hn).mp ⟨hu.heat,hb,hu.spatial_analytic domain_open hi⟩
  intro h
  obtain ⟨hu,hb,_⟩ := (classification hi hc hn).mpr h
  obtain ⟨d,c,he⟩ := h
  refine ⟨hu.classical domain_open hi ?_,hb⟩
  intro t ht x hx
  have hd : ContDiff ℝ 1 (fun z : ℝ × Point => d*p z.2 + c) :=
    (contDiff_const.mul ((Separation.mode_a.1.of_le (by decide)).comp contDiff_snd)).add
      contDiff_const
  apply hd.contDiffAt.congr_of_eventuallyEq
  filter_upwards [(hi.prod domain_open).mem_nhds
    (show (t,x) ∈ I ×ˢ domain from ⟨ht,hx⟩)] with z hz
  exact he _ hz.1 _ hz.2

theorem classical_obstruction (hi : IsOpen I) (hu : ClassicalOn domain I u)
    (hb : ∀ s ∈ I, basicOnFibres a b domain (u s))
    {x : Point} (hx : x ∈ domain) : ¬ Spanning u I x :=
  no_spanning hi hu.heat hb (hu.spatial_analytic domain_open hi) hx

theorem classical_witness (hi : IsOpen I) : ClassicalOn domain I witness := by
  apply arc_solution.1.classical _ domain_open hi
  unfold Function.uncurry witness p Separation.a z
  fun_prop

end Cover


end Heat.Flows
