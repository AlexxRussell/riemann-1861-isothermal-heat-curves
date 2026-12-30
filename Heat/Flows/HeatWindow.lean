module

public import Heat.Flows.HeatVector
public import Mathlib.Topology.Order.ProjIcc

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Thermal
open scoped NNReal ENNReal

open MeasureTheory

variable {a b t r : ℝ} {B : Set Point} {I : Set ℝ} {u : ℝ → Scalar} {p : Point}

def window (hab : a ≤ b) (g : C(Icc a b,ℝ)) (t : ℝ) : ℝ := g (projIcc a b hab t)

lemma window_cont (hab : a ≤ b) (g : C(Icc a b,ℝ)) : Continuous (window hab g) :=
  g.continuous.comp continuous_projIcc

lemma window_eq (hab : a ≤ b) (g : C(Icc a b,ℝ)) (ht : t ∈ Icc a b) :
    window hab g t = g ⟨t,ht⟩ := by rw [window,projIcc_of_mem _ ht]

def cumulative (hab : a ≤ b) (s t : ℝ) : C(Icc a b,ℝ) →L[ℝ] ℝ :=
  let L : C(Icc a b,ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun g => ∫ z in s..t, window hab g z
      map_add' := fun f g => intervalIntegral.integral_add
        ((window_cont hab f).intervalIntegrable _ _) ((window_cont hab g).intervalIntegrable _ _)
      map_smul' := fun r f => intervalIntegral.integral_const_mul r (window hab f) }
  L.mkContinuous |t-s| (by
    intro g
    rw [mul_comm]
    exact intervalIntegral.norm_integral_le_of_norm_le_const
      (f := window hab g) (fun _ _ => g.norm_coe_le_norm _))

lemma cumulative_deriv (hab : a ≤ b) (g : C(Icc a b,ℝ)) (s t : ℝ) :
    HasDerivAt (fun z => cumulative hab s z g) (window hab g t) t := by
  have hc := window_cont hab g
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable s t)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

lemma cumulative_eq (hab : a ≤ b) {g : C(Icc a b,ℝ)} {f : ℝ → ℝ}
    (he : ∀ z ∈ Icc a b, HasDerivAt f (window hab g z) z)
    (ht : t ∈ Icc a b) (hr : r ∈ Icc a b) :
    cumulative hab t r g = f r - f t :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z hz => he z (uIcc_subset_Icc ht hr hz))
    ((window_cont hab g).intervalIntegrable _ _)

/-- One interval strictly inside the time domain, with the marked time
in its interior. No connectedness of the time domain is needed. -/
lemma window_inside (hi : IsOpen I) (ht : t ∈ I) :
    ∃ a b, t ∈ Ioo a b ∧ Icc a b ⊆ I := by
  obtain ⟨l,r,h₀,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hi.mem_nhds ht)
  obtain ⟨a,ha,ha'⟩ := exists_between h₀.1
  obtain ⟨b,hb,hb'⟩ := exists_between h₀.2
  exact ⟨a,b,⟨ha',hb⟩,fun _ hw => hs ⟨ha.trans_le hw.1,hw.2.trans_lt hb'⟩⟩

variable {F : Point → C(Icc a b,ℝ)}

def Represents (F : Point → C(Icc a b,ℝ)) (u : ℝ → Scalar) (p : Point) :=
  AnalyticAt ℝ F p ∧ ∀ᶠ x in 𝓝 p, ∀ s : Icc a b, F x s = u s x

lemma Represents.eval (h : Represents F u p) (ht : t ∈ Icc a b) :
    ((ContinuousMap.evalCLM ℝ (⟨t,ht⟩ : Icc a b)) ∘ F) =ᶠ[𝓝 p] u t :=
  h.2.mono fun _ he => he ⟨t,ht⟩

lemma Represents.lap (h : Represents F u p) : Represents (traceLap F) (timeLap u) p := by
  refine ⟨ana_trace h.1,?_⟩
  filter_upwards [h.1.eventually_analyticAt,eventually_eventually_nhds.mpr h.2] with x hx he s
  have hg : Represents F u x := ⟨hx,he⟩
  exact (trace_post hx (ContinuousMap.evalCLM ℝ s)).symm.trans (lap_congr (hg.eval s.property))

lemma Represents.partial (h : Represents F u p) (i : Fin 3) :
    Represents (dir i F) (fun t => coordinate i (u t)) p := by
  refine ⟨ana_dir h.1 _,?_⟩
  filter_upwards [h.1.eventually_analyticAt,eventually_eventually_nhds.mpr h.2] with x hx he s
  have hg : Represents F u x := ⟨hx,he⟩
  exact (dir_post hx (ContinuousMap.evalCLM ℝ s) i).symm.trans (coord_congr (hg.eval s.property) i)

lemma Represents.cont (h : Represents F u p) (ht : t ∈ Ioo a b) :
    ContinuousAt (Function.uncurry u) (t,p) := by
  let hab := ht.1.le.trans ht.2.le
  have hc : ContinuousAt (fun z : ℝ × Point => F z.2 (projIcc a b hab z.1)) (t,p) :=
    (h.1.continuousAt.comp (f := Prod.snd) continuousAt_snd).eval
      (continuous_projIcc.continuousAt.comp continuousAt_fst)
  apply hc.congr
  filter_upwards [continuous_snd.continuousAt.eventually h.2,
    continuous_fst.continuousAt.eventually (isOpen_Ioo.mem_nhds ht)] with z hz hz'
  rw [projIcc_of_mem _ (Ioo_subset_Icc_self hz')]
  exact hz _

end Thermal
end Heat.Flows
