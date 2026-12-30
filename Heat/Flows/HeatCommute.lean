module

public import Heat.Flows.HeatWindow

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Thermal
open scoped NNReal ENNReal

variable {a b t r : ℝ} {B : Set Point} {I : Set ℝ} {u v : ℝ → Scalar} {p : Point}
    {F G : Point → C(Icc a b,ℝ)}

/-- Heat evolution on the compact window as a collection of bounded
linear identities, with no differentiation in the parameter. -/
def IntegralLaw (F G : Point → C(Icc a b,ℝ)) (p : Point) :=
  ∀ s r : Icc a b, ∀ᶠ x in 𝓝 p,
    cumulative (s.property.1.trans s.property.2) s r (G x) = F x r - F x s

lemma integral_law (hu : Represents F u p) (hv : Represents G v p)
    (he : ∀ᶠ x in 𝓝 p, ∀ s ∈ Icc a b, HasDerivAt (fun t => u t x) (v s x) s) :
    IntegralLaw F G p := by
  intro s r
  filter_upwards [hu.2,hv.2,he] with x hx hy hh
  rw [hx,hx]
  refine cumulative_eq (f := fun t => u t x) (g := G x) _ ?_ s.property r.property
  intro z hz
  rw [window_eq _ _ hz,hy]
  exact hh _ hz

lemma IntegralLaw.trace (h : IntegralLaw F G p) (hF : AnalyticAt ℝ F p)
    (hG : AnalyticAt ℝ G p) : IntegralLaw (traceLap F) (traceLap G) p := by
  intro s r
  filter_upwards [eventually_eventually_nhds.mpr (h s r),hF.eventually_analyticAt,
    hG.eventually_analyticAt] with x he hf hg
  let L := cumulative (s.property.1.trans s.property.2) s r
  let M : C(Icc a b,ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ r - ContinuousMap.evalCLM ℝ s
  have h₀ : L ∘ G =ᶠ[𝓝 x] M ∘ F := he
  exact (trace_post hg L).symm.trans ((lap_congr h₀).trans (trace_post hf M))

lemma IntegralLaw.partial (h : IntegralLaw F G p) (hF : AnalyticAt ℝ F p)
    (hG : AnalyticAt ℝ G p) (i : Fin 3) : IntegralLaw (dir i F) (dir i G) p := by
  intro s r
  filter_upwards [eventually_eventually_nhds.mpr (h s r),hF.eventually_analyticAt,
    hG.eventually_analyticAt] with x he hf hg
  let L := cumulative (s.property.1.trans s.property.2) s r
  let M : C(Icc a b,ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ r - ContinuousMap.evalCLM ℝ s
  have h₀ : L ∘ G =ᶠ[𝓝 x] M ∘ F := he
  exact (dir_post hg L i).symm.trans ((coord_congr h₀ i).trans (dir_post hf M i))

lemma IntegralLaw.deriv (h : IntegralLaw F G p) (hu : Represents F u p)
    (hv : Represents G v p) (ht : t ∈ Ioo a b) : HasDerivAt (fun r => u r p) (v t p) t := by
  let s : Icc a b := ⟨t,Ioo_subset_Icc_self ht⟩
  have hd := (cumulative_deriv (s.property.1.trans s.property.2) (G p) t t).add_const (u t p)
  rw [window_eq _ _ s.property,hv.2.self_of_nhds] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with z hz
  let r : Icc a b := ⟨z,Ioo_subset_Icc_self hz⟩
  have he := (h s r).self_of_nhds
  rw [hu.2.self_of_nhds,hu.2.self_of_nhds] at he
  exact ((sub_add_cancel (u z p) (u t p)).symm.trans
    (congrArg (· + u t p) he.symm))

lemma window_solution (ho : IsOpen B) (hi : IsOpen I) (h : ClassicalOn B I u)
    (ht : t ∈ I) (hp : p ∈ B) :
    ∃ a b, t ∈ Ioo a b ∧ ∃ F : Point → C(Icc a b,ℝ),
      Represents F u p ∧ IntegralLaw F (traceLap F) p := by
  obtain ⟨a,b,ht',hs⟩ := window_inside hi ht
  obtain ⟨F,hF,he⟩ := h.uniform_analytic ho hi hp isCompact_Icc
    ⟨t,Ioo_subset_Icc_self ht'⟩ hs
  have hh : Represents F u p := ⟨hF,he⟩
  exact ⟨a,b,ht',F,hh,integral_law hh hh.lap
    (Eventually.mono (show ∀ᶠ x in 𝓝 p, x ∈ B from ho.mem_nhds hp)
      (fun x hx r hr => (h.heat _ (hs hr) x hx).2))⟩

end Thermal
end Heat.Flows
