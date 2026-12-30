module

public import Heat.Flows.HeatGreen
public import Heat.Flows.GaussianLimit
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Thermal
open scoped NNReal ENNReal

open MeasureTheory

variable {v j : ℝ → Scalar} {p : Point} {δ s : ℝ} {K L : Set Point}

def defect (v j : ℝ → Scalar) (s : ℝ) (y : Point) := laplacian (v s) y - j s y

def joint (I : Set ℝ) (w : ℝ → Scalar) :=
  ∀ s ∈ I, ∀ y, ContinuousAt (Function.uncurry w) (s,y)

lemma joint.slice {I : Set ℝ} {w : ℝ → Scalar} (h : joint I w) (hs : s ∈ I) :
    Continuous (w s) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  exact (h s hs y).comp (f := fun x => (s,x)) (by fun_prop)

/-- Compactly supported data at times t - s²/4. Both the signal
and its time derivative have a common compact support bound. The
defect in the heat equation is supported away from the observation
point p, uniformly down to s = 0. -/
structure Localized (v j : ℝ → Scalar) (p : Point) (δ : ℝ) (K L : Set Point) : Prop where
  pos : 0 < δ
  outer : IsCompact K
  shell : IsCompact L
  away : p ∉ L
  smooth : ∀ s ∈ Icc 0 δ, ContDiff ℝ 2 (v s)
  cv : joint (Icc 0 δ) v
  cj : joint (Icc 0 δ) j
  ch : joint (Icc 0 δ) (defect v j)
  deriv : ∀ s ∈ Icc 0 δ, ∀ y, HasDerivAt (fun t => v t y) (-(s/2)*j s y) s
  outside : ∀ s ∈ Icc 0 δ, ∀ y, y ∉ K → v s y = 0 ∧ j s y = 0
  off : ∀ s ∈ Icc 0 δ, ∀ y, y ∉ L → defect v j s y = 0

theorem Localized.limit (h : Localized v j p δ K L) (x : Point) :
    Tendsto (average v x) (𝓝[>] 0) (𝓝 (v 0 x * mass)) := by
  have hm : ∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ Icc 0 δ :=
    Icc_mem_nhdsGT h.pos
  have hc : ContinuousOn (Function.uncurry v) (Icc 0 δ ×ˢ K) :=
    fun z hz => (h.cv _ hz.1 z.2).continuousWithinAt
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod h.outer).exists_bound_of_continuousOn hc
  apply average_limit x (hm.mono fun _ hs => (h.smooth _ hs).continuous)
    (h.cv 0 (left_mem_Icc.mpr h.pos.le) x) (C := max C 0)
  filter_upwards [hm] with s hs
  intro y
  by_cases hy : y ∈ K
  · exact (hC (s,y) ⟨hs,hy⟩).trans (le_max_left _ _)
  rw [(h.outside s hs y hy).1,norm_zero]
  exact le_max_right _ _

lemma compact_derivative {F G : ℝ → Scalar} {J : Set ℝ} (hk : IsCompact K)
    (hj : IsCompact J) (hs : J ∈ 𝓝 s) (hf : ∀ t ∈ J, Continuous (F t))
    (hg : joint J G)
    (hz : ∀ t ∈ J, ∀ y, y ∉ K → F t y = 0 ∧ G t y = 0)
    (hd : ∀ t ∈ J, ∀ y, HasDerivAt (fun t => F t y) (G t y) t) :
    HasDerivAt (fun t => ∫ y, F t y) (∫ y, G s y) s := by
  have h₀ : s ∈ J := mem_of_mem_nhds hs
  have hc : ContinuousOn (Function.uncurry G) (J ×ˢ K) :=
    fun z hz => (hg _ hz.1 z.2).continuousWithinAt
  obtain ⟨C,hC⟩ := (hj.prod hk).exists_bound_of_continuousOn hc
  have hi : IntegrableOn (fun _ : Point => C) K :=
    integrableOn_const hk.measure_lt_top.ne
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) (μ := volume.restrict K) hs
    (Eventually.mono hs fun t ht => (hf t ht).aestronglyMeasurable)
    ((hf s h₀).continuousOn.integrableOn_compact hk) (hg.slice h₀).aestronglyMeasurable
    ((ae_restrict_mem hk.measurableSet).mono fun y hy t ht => hC (t,y) ⟨ht,hy⟩)
    hi (Eventually.of_forall fun y t ht => hd t ht y)).2
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => (hz s h₀ y hy).2)] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [hs] with t ht
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => (hz t ht y hy).1)).symm

end Thermal
end Heat.Flows
