module

public import Heat.Flows.Second

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Quadratic

variable {f g : Scalar} {B : Set Point}

/-- A witness is transported with the spatial isometry. Its value
at each time remains constant on whole fibres of the original map. -/
theorem Listed.realized (h : Listed f g) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (p : Point) (r : ℝ) (hr : ∀ x ∈ ball p r, regular f g x) : Realized f g (ball p r) := by
  obtain ⟨f',g',⟨R,a,b,c,d,e,j,hn,h₁,h₂⟩,hm⟩ := h
  let U := R.act ⁻¹' ball p r
  have h₁' : f' = mix (f ∘ R.act) (g ∘ R.act) a b c := funext h₁
  have h₂' : g' = mix (f ∘ R.act) (g ∘ R.act) d e j := funext h₂
  subst f' g'
  have hU : U = ball (R.rev.act p) r := R.pull_ball p r
  have hy {x} (hx : x ∈ ball p r) : R.rev.act x ∈ U := by
    change R.act (R.rev.act x) ∈ ball p r
    rwa [R.act_rev]
  obtain ⟨u,hu,hc₂,hb,hs⟩ := hm.realized (B := U) (R.convex (convex_physical_ball _ _)).isPreconnected
    (by rw [hU]; exact bounded_physical_ball _ _)
    (fun x hx => (mix.reg (hf.comp R.smooth) (hg.comp R.smooth) hn).mpr
      ((R.regular_iff hf hg x).mpr (hr _ hx)))
  refine ⟨fun t => u t ∘ R.rev.act,R.rev.caloric hu,
    hc₂.comp (contDiff_fst.prodMk (R.rev.smooth.comp contDiff_snd)),?_,
    fun I hi ht x hx => R.rev.spanning hu (hs I hi ht _ (hy hx))⟩
  intro t x hx y hy' he
  apply hb t _ (hy hx) _ (hy hy')
  apply pair_eq_iff.mpr
  apply (mix.same hn).mpr
  simp only [Function.comp_apply,R.act_rev]
  exact pair_eq_iff.mp he

end Quadratic

end Heat.Flows
