module

public import Heat.Flows.HeatMajorant

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Thermal
open scoped NNReal ENNReal

variable {B K : Set Point} {I J : Set ℝ} {u : ℝ → Scalar} {p : Point}

def GevreyTwo (u : ℝ → Scalar) (K : Set Point) (J : Set ℝ) : Prop :=
  ∃ C A : ℝ, 0 < C ∧ 0 < A ∧ ∀ x ∈ K, ∀ t ∈ J, ∀ n : ℕ,
    |iteratedDeriv n (fun r => u r x) t| ≤ C * A^n * (n.factorial : ℝ)^2

lemma GevreyTwo.mono {K' : Set Point} (h : GevreyTwo u K J) (hs : K' ⊆ K) : GevreyTwo u K' J := by
  obtain ⟨C,A,hc,ha,h⟩ := h
  exact ⟨C,A,hc,ha,fun x hx => h x (hs hx)⟩

lemma GevreyTwo.union {K' : Set Point} (h : GevreyTwo u K J) (h' : GevreyTwo u K' J) :
    GevreyTwo u (K ∪ K') J := by
  obtain ⟨C,A,hc,ha,h⟩ := h
  obtain ⟨D,L,hd,hl,h'⟩ := h'
  refine ⟨max C D,max A L,lt_max_of_lt_left hc,lt_max_of_lt_left ha,?_⟩
  rintro x (hx|hx) t ht n
  · apply (h x hx t ht n).trans
    gcongr <;> exact le_max_left _ _
  · apply (h' x hx t ht n).trans
    gcongr <;> exact le_max_right _ _

lemma power_eval [CompactSpace J] {F : Point → C(J,ℝ)} (h : AnalyticAt ℝ F p)
    (he : ∀ᶠ x in 𝓝 p, ∀ t : J, F x t = u t x) (n : ℕ) (t : J) :
    (traceLap^[n] F) p t = (timeLap^[n] u) t p := by
  induction n generalizing p with
  | zero => exact he.self_of_nhds t
  | succ n ih =>
    have hd : AnalyticAt ℝ (traceLap^[n] F) p := by
      clear ih
      induction n with
      | zero => exact h
      | succ n hi => rw [Function.iterate_succ_apply']; exact ana_trace hi
    have hh : (ContinuousMap.evalCLM ℝ t) ∘ (traceLap^[n] F) =ᶠ[𝓝 p] (timeLap^[n] u) t := by
      filter_upwards [h.eventually_analyticAt,eventually_eventually_nhds.mpr he] with x hx hs
      exact ih hx hs
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact (trace_post hd (ContinuousMap.evalCLM ℝ t)).symm.trans (lap_congr hh)

theorem local_gevrey (ho : IsOpen B) (hi : IsOpen I) (h : ClassicalOn B I u)
    (hp : p ∈ B) (hc : IsCompact J) (hn : J.Nonempty) (hj : J ⊆ I) :
    ∃ U ∈ 𝓝 p, GevreyTwo u U J := by
  let : CompactSpace J := isCompact_iff_compactSpace.mp hc
  obtain ⟨F,hF,he⟩ := h.uniform_analytic ho hi hp hc hn hj
  obtain ⟨C,A,hc',ha,hh⟩ := analytic_bounds hF
  have hm : ∀ᶠ x in 𝓝 p, ∀ t ∈ J, ∀ n : ℕ,
      |iteratedDeriv n (fun r => u r x) t| ≤ C * (12*A^2)^n * (n.factorial : ℝ)^2 := by
    filter_upwards [ho.mem_nhds hp,hF.eventually_analyticAt,eventually_eventually_nhds.mpr he,hh]
      with x hx hd he' hw t ht n
    rw [h.iterated_time ho hi hx n (hj ht),← power_eval hd he' n ⟨t,ht⟩]
    exact (((traceLap^[n] F) x).norm_coe_le_norm ⟨t,ht⟩).trans
      (norm_powers_bound hd hc' ha hw n)
  exact ⟨_,hm,C,12*A^2,hc',by positivity,fun _ hx => hx⟩

end Thermal

open Thermal

/-- Interior Gevrey-2 estimates on every compact product in an open
domain. The constants can depend on the indicated spatial derivative. -/
theorem ClassicalOn.gevrey_two {B K : Set Point} {I J : Set ℝ} {u : ℝ → Scalar}
    (h : ClassicalOn B I u) (ho : IsOpen B) (hi : IsOpen I) (hk : IsCompact K) (hs : K ⊆ B)
    (hc : IsCompact J) (hj : J ⊆ I) (l : List (Fin 3)) : GevreyTwo (spatialJet l u) K J := by
  by_cases hn : J.Nonempty
  · apply hk.induction_on (p := fun X => GevreyTwo (spatialJet l u) X J)
    · exact ⟨1,1,one_pos,one_pos,fun _ hx => False.elim hx⟩
    · exact fun _ _ h₀ h₁ => h₁.mono h₀
    · exact fun _ _ h₀ h₁ => h₀.union h₁
    intro p hp
    obtain ⟨U,hU,he⟩ := local_gevrey ho hi (h.spatialJet_solution ho hi l) (hs hp) hc hn hj
    exact ⟨U,mem_nhdsWithin_of_mem_nhds hU,he⟩
  exact ⟨1,1,one_pos,one_pos,fun _ _ t ht => (hn ⟨t,ht⟩).elim⟩


end Heat.Flows
