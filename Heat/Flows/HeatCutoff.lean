module

public import Heat.Flows.HeatAnalytic
public import Heat.Flows.Glue
public import Heat.Flows.Relations
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


/-- The joint regularity needed below follows from the usual C² in space,
C¹ in time hypothesis. Only the sum of the unmixed second derivatives
needs to be jointly continuous. -/
structure ClassicalOn (B : Set Point) (I : Set ℝ) (u : ℝ → Scalar) : Prop where
  heat : CaloricOn B I u
  field : ∀ t ∈ I, ∀ y ∈ B, ContinuousAt (Function.uncurry u) (t,y)
  grad : ∀ t ∈ I, ∀ y ∈ B, ∀ i,
    ContinuousAt (fun z : ℝ × Point => coordinate i (u z.1) z.2) (t,y)
  lap : ∀ t ∈ I, ∀ y ∈ B,
    ContinuousAt (fun z : ℝ × Point => laplacian (u z.1) z.2) (t,y)

namespace Thermal

variable {f g : Scalar} {p : Point}

lemma partial_product (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p)
    (i : Fin 3) :
    coordinate i (fun y => f y * g y) p =
      coordinate i f p * g p + f p * coordinate i g p := by
  simpa only [coordinate,Function.update_eq_self] using
    ((partial_at' hf i).fun_mul (partial_at' hg i)).deriv

lemma lap_product (hf : ContDiffAt ℝ 2 f p) (hg : ContDiffAt ℝ 2 g p) :
    laplacian (fun y => f y * g y) p =
      laplacian f p * g p + f p * laplacian g p +
      2 * ∑ i, coordinate i f p * coordinate i g p := by
  have he (i) : coordinate i (fun y => f y * g y) =ᶠ[𝓝 p]
      fun y => coordinate i f y * g y + f y * coordinate i g y := by
    filter_upwards [hf.eventually (by decide),hg.eventually (by decide)] with y hy hz
    exact partial_product (hy.differentiableAt (by decide)) (hz.differentiableAt (by decide)) i
  have hs (i) :
      coordinate i (coordinate i (fun y => f y * g y)) p =
        coordinate i (coordinate i f) p * g p + coordinate i f p * coordinate i g p +
        (coordinate i f p * coordinate i g p + f p * coordinate i (coordinate i g) p) := by
    rw [coord_congr (he i)]
    have h₁ := (partial_at' (partial_at_diff hf i) i).fun_mul
      (partial_at' (hg.differentiableAt (by decide)) i)
    have h₂ := (partial_at' (hf.differentiableAt (by decide)) i).fun_mul
      (partial_at' (partial_at_diff hg i) i)
    simpa only [coordinate,Function.update_eq_self] using (h₁.fun_add h₂).deriv
  simp only [lap_sum,hs,Fin.sum_univ_three]
  ring

def lag (t s : ℝ) := t - s^2/4

lemma lag_deriv (t s : ℝ) : HasDerivAt (lag t) (-(s/2)) s := by
  unfold lag
  convert (((hasDerivAt_id' s).fun_pow 2).div_const 4).const_sub t using 1
  ring

lemma lag_cont (t : ℝ) : Continuous (lag t) :=
  continuous_iff_continuousAt.mpr fun s => (lag_deriv t s).continuousAt

variable {B : Set Point} {I : Set ℝ} {t δ : ℝ} {u : ℝ → Scalar} {χ : Scalar}

/-- The lagged spatial cutoff and the corresponding cutoff of the
original heat derivative. -/
def masked (χ : Scalar) (u : ℝ → Scalar) (t s : ℝ) (y : Point) := χ y * u (lag t s) y

def timeLap (u : ℝ → Scalar) (t : ℝ) := laplacian (u t)

lemma mask_zero {y : Point} (hy : y ∉ tsupport χ) (u : ℝ → Scalar) (t s : ℝ) :
    masked χ u t s =ᶠ[𝓝 y] (fun _ => 0) := by
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
  simp only [masked,hz,Pi.zero_apply,zero_mul]

lemma defect_zero {y : Point} (hy : y ∉ tsupport χ) (u : ℝ → Scalar) (t s : ℝ) :
    defect (masked χ u t) (masked χ (timeLap u) t) s y = 0 := by
  rw [defect,lap_congr (mask_zero hy u t s),(mask_zero hy (timeLap u) t s).eq_of_nhds]
  simp [laplacian,coordinate]


lemma joint_masked (hχ : Continuous χ) (hk : tsupport χ ⊆ B)
    (ht : ∀ s ∈ Icc 0 δ, lag t s ∈ I)
    (hc : ∀ r ∈ I, ∀ y ∈ B, ContinuousAt (Function.uncurry u) (r,y)) :
    joint (Icc 0 δ) (masked χ u t) := by
  intro s hs y
  by_cases hy : y ∈ tsupport χ
  · have he := (hc _ (ht s hs) y (hk hy)).comp (x := (s,y))
      (f := fun z : ℝ × Point => (lag t z.1,z.2))
      (((lag_cont t).comp continuous_fst).prodMk continuous_snd).continuousAt
    exact (hχ.comp continuous_snd).continuousAt.mul he
  · apply (show ContinuousAt (fun _ : ℝ × Point => (0:ℝ)) (s,y) from continuousAt_const).congr
    filter_upwards [continuous_snd.continuousAt.eventually
      (show ∀ᶠ w in 𝓝 y, w ∉ tsupport χ from (isClosed_tsupport χ).isOpen_compl.mem_nhds hy)]
      with z hz
    exact (mask_zero hz u t z.1).eq_of_nhds.symm

lemma smooth_masked (hχ : ContDiff ℝ 2 χ) (hk : tsupport χ ⊆ B)
    {s : ℝ} (ht : lag t s ∈ I) (h : ClassicalOn B I u) :
    ContDiff ℝ 2 (masked χ u t s) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ tsupport χ
  · exact hχ.contDiffAt.mul (h.heat _ ht y (hk hy)).1
  · exact contDiffAt_const.congr_of_eventuallyEq (mask_zero hy _ _ _)

lemma masked_deriv (hk : tsupport χ ⊆ B)
    {s : ℝ} (ht : lag t s ∈ I) (h : ClassicalOn B I u) (y : Point) :
    HasDerivAt (fun r => masked χ u t r y) (-(s/2)*masked χ (timeLap u) t s y) s := by
  by_cases hy : y ∈ tsupport χ
  · have hd := ((h.heat _ ht y (hk hy)).2.scomp s (lag_deriv t s)).const_mul (χ y)
    apply hd.congr_deriv
    simp only [masked,timeLap,smul_eq_mul]
    ring
  · have he := (notMem_tsupport_iff_eventuallyEq.mp hy).eq_of_nhds
    simp only [masked,he,Pi.zero_apply,zero_mul,mul_zero]
    exact hasDerivAt_const _ _


lemma joint_defect (ho : IsOpen B) (hi : IsOpen I) (h : ClassicalOn B I u)
    (hχ : ContDiff ℝ 2 χ) (hk : tsupport χ ⊆ B)
    (ht : ∀ s ∈ Icc 0 δ, lag t s ∈ I) :
    joint (Icc 0 δ) (defect (masked χ u t) (masked χ (timeLap u) t)) := by
  intro s hs y
  by_cases hy : y ∈ tsupport χ
  · let τ := fun z : ℝ × Point => (lag t z.1,z.2)
    have hc : ContinuousAt τ (s,y) :=
      (((lag_cont t).comp continuous_fst).prodMk continuous_snd).continuousAt
    have h₁ : ContinuousAt (fun z : ℝ × Point => laplacian χ z.2 * u (τ z).1 z.2)
        (s,y) :=
      ((lap_cont hχ).comp continuous_snd).continuousAt.mul
        ((h.field _ (ht s hs) _ (hk hy)).comp (f := τ) (x := (s,y)) hc)
    have h₂ (i) : ContinuousAt (fun z : ℝ × Point =>
        coordinate i χ z.2 * coordinate i (u (τ z).1) z.2) (s,y) :=
      ((partial_cont (hχ.of_le (by decide)) i).comp continuous_snd).continuousAt.mul
        ((h.grad _ (ht s hs) _ (hk hy) i).comp (f := τ) (x := (s,y)) hc)
    have hsum : ContinuousAt (fun z : ℝ × Point =>
        ∑ i, coordinate i χ z.2 * coordinate i (u (τ z).1) z.2) (s,y) := by
      simp only [Fin.sum_univ_three]
      exact ((h₂ 0).add (h₂ 1)).add (h₂ 2)
    have hh := h₁.add ((continuousAt_const (y := (2:ℝ))).mul
      hsum)
    apply hh.congr
    filter_upwards [hc.eventually ((hi.prod ho).mem_nhds
      (show τ (s,y) ∈ I ×ˢ B from ⟨ht _ hs,hk hy⟩))] with z hz
    have hu := (h.heat _ hz.1 _ hz.2).1
    change laplacian χ z.2 * u (τ z).1 z.2 +
        2 * (∑ i, coordinate i χ z.2 * coordinate i (u (τ z).1) z.2) =
      laplacian (fun w => χ w * u (τ z).1 w) z.2 - χ z.2 * laplacian (u (τ z).1) z.2
    rw [lap_product hχ.contDiffAt hu]
    ring
  · apply (show ContinuousAt (fun _ : ℝ × Point => (0:ℝ)) (s,y) from continuousAt_const).congr
    filter_upwards [continuous_snd.continuousAt.eventually
      (show ∀ᶠ w in 𝓝 y, w ∉ tsupport χ from (isClosed_tsupport χ).isOpen_compl.mem_nhds hy)]
      with z hz
    exact (defect_zero hz u t z.1).symm


theorem localize (ho : IsOpen B) (hi : IsOpen I) (h : ClassicalOn B I u)
    (hχ : ContDiff ℝ 2 χ) (hc : HasCompactSupport χ)
    (he : χ =ᶠ[𝓝 p] 1) (hk : tsupport χ ⊆ B)
    (hδ : 0 < δ) (ht : ∀ s ∈ Icc 0 δ, lag t s ∈ I) :
    Localized (masked χ u t) (masked χ (timeLap u) t) p δ
      (tsupport χ) (tsupport χ \ interior {y | χ y = 1}) := by
  have hh : p ∈ interior {y | χ y = 1} := mem_interior_iff_mem_nhds.mpr he
  refine ⟨hδ,hc,hc.diff isOpen_interior,fun hw => hw.2 hh,
    fun _ hs => smooth_masked hχ hk (ht _ hs) h,
    joint_masked hχ.continuous hk ht h.field,
    joint_masked hχ.continuous hk ht h.lap,
    joint_defect ho hi h hχ hk ht,fun _ hs => masked_deriv hk (ht _ hs) h,
    fun s _ y hy => ⟨(mask_zero hy _ _ _).eq_of_nhds,(mask_zero hy _ _ _).eq_of_nhds⟩,?_⟩
  intro s _ y hy
  by_cases hw : y ∈ tsupport χ
  · have h₁ : ∀ᶠ w in 𝓝 y, χ w = 1 :=
      mem_interior_iff_mem_nhds.mp (by_contra fun hn => hy ⟨hw,hn⟩)
    have h₂ : masked χ u t s =ᶠ[𝓝 y] u (lag t s) := by
      filter_upwards [h₁] with w hw'
      rw [masked,hw',one_mul]
    rw [defect,lap_congr h₂,masked,h₁.self_of_nhds,one_mul,timeLap,sub_self]
  exact defect_zero hw _ _ _

end Thermal

open Thermal

/-- Interior spatial analyticity for classical heat solutions. The proof
uses a compact spatial cutoff, two integrations by parts, a Gaussian
approximate identity, and a power series with uniform radius on the
support of the cutoff defect. No global growth condition is required. -/
theorem ClassicalOn.spatial_analytic {B : Set Point} {I : Set ℝ}
    {u : ℝ → Scalar} (h : ClassicalOn B I u) (ho : IsOpen B) (hi : IsOpen I) :
    ∀ t ∈ I, AnalyticOnNhd ℝ (u t) B := by
  intro t ht p hp
  obtain ⟨ε,hε,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hp)
  let χ : ContDiffBump p := ⟨ε/2,ε,half_pos hε,half_lt_self hε⟩
  have hk : tsupport (χ : Scalar) ⊆ B := by
    rw [χ.tsupport_eq]
    exact hsub
  have hm : lag t ⁻¹' I ∈ 𝓝 (0:ℝ) :=
    (lag_cont t).continuousAt.preimage_mem_nhds (hi.mem_nhds (by simpa [lag]))
  obtain ⟨δ,hδ,hδ'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hm
  have hh (s) (hs : s ∈ Icc 0 δ) : lag t s ∈ I := by
    apply hδ'
    rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_of_nonneg hs.1]
    exact hs.2
  have hl := localize ho hi h (χ.contDiff (n := 2)) χ.hasCompactSupport
    χ.eventuallyEq_one hk hδ hh
  apply hl.analytic.congr
  filter_upwards [χ.eventuallyEq_one] with z hz
  simp [masked,hz,lag]


end Heat.Flows
