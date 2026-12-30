module

public import Heat.Helmholtz.Frequency
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

/-! Differentiation of angular coefficients on an open interval of radii. -/

noncomputable section
namespace Heat.Helmholtz.Cyl
open Set Filter MeasureTheory
open scoped Topology NNReal

variable {F G : ℝ → ℝ → ℂ} {U : Set ℝ} {r : ℝ}

def ContinuousFamily (U : Set ℝ) (F : ℝ → ℝ → ℂ) :=
  ∀ r ∈ U, ∀ θ, ContinuousAt (Function.uncurry F) (r,θ)

lemma ContinuousFamily.cont (hF : ContinuousFamily U F) (hr : r ∈ U) : Continuous (F r) := by
  apply continuous_iff_continuousAt.mpr
  intro θ
  exact (hF r hr θ).comp (f := fun t => (r,t)) (continuous_const.prodMk continuous_id).continuousAt

lemma parametric {r : ℝ} (hr : U ∈ 𝓝 r)
    (hF : ContinuousFamily U F) (hG : ContinuousFamily U G)
    (hd : ∀ t ∈ U, ∀ θ, HasDerivAt (fun s => F s θ) (G t θ) t) :
    HasDerivAt (fun s => ∫ θ in (0:ℝ)..period, F s θ)
      (∫ θ in (0:ℝ)..period, G r θ) r := by
  obtain ⟨δ,hδ,hi⟩ := Metric.mem_nhds_iff.mp (show U ∈ 𝓝 r from hr)
  let J := Metric.closedBall r (δ/2)
  have hJ : IsCompact J := isCompact_closedBall _ _
  have hs : J ⊆ U := (Metric.closedBall_subset_ball (by linarith : δ/2 < δ)).trans hi
  have hc : ContinuousOn (Function.uncurry G) (J ×ˢ Icc 0 period) :=
    fun x hx => (hG _ (hs hx.1) _).continuousWithinAt
  obtain ⟨K,hK⟩ := (hJ.prod isCompact_Icc).exists_bound_of_continuousOn hc
  simp only [intervalIntegral.integral_of_le period_pos.le]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) (μ := volume.restrict (Ioc 0 period))
    (s := J) (bound := fun _ => K)
    (Metric.closedBall_mem_nhds _ (by positivity))
    ((eventually_mem_set.mpr hr).mono fun s h => (hF.cont h).aestronglyMeasurable)
    (hF.cont (mem_of_mem_nhds hr) |>.integrableOn_Icc |>.mono_set Ioc_subset_Icc_self)
    (hG.cont (mem_of_mem_nhds hr) |>.aestronglyMeasurable) ?_ (integrable_const K) ?_).2
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    intro t ht
    exact hK (t,θ) ⟨ht,Ioc_subset_Icc_self hθ⟩
  exact ae_of_all _ (fun θ t ht => hd t (hs ht) θ)

lemma ContinuousFamily.weight (h : ContinuousFamily U F) (n : ℤ) :
    ContinuousFamily U (fun s θ => wave n θ * F s θ) :=
  fun s hs θ => ((wave_continuous n).comp continuous_snd).continuousAt.mul (h s hs θ)

lemma freq_d (hr : U ∈ 𝓝 r) (hF : ContinuousFamily U F) (hG : ContinuousFamily U G)
    (hd : ∀ t ∈ U, ∀ θ, HasDerivAt (fun s => F s θ) (G t θ) t) (n : ℤ) :
    HasDerivAt (fun s => freq (F s) n) (freq (G r) n) r := by
  simp only [freq_integral]
  exact (parametric hr (hF.weight (-n)) (hG.weight (-n))
    (fun s hs θ => (hd s hs θ).const_mul _)).const_smul (1 / period : ℝ)

lemma freq_scale (f : ℝ → ℂ) (c : ℂ) (n : ℤ) :
    freq (fun θ => c * f θ) n = c * freq f n :=
  AddCircle.fourierCoeffOn_const_mul f c n period_pos

lemma freq_sub {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) (n : ℤ) :
    freq (fun θ => f θ - g θ) n = freq f n - freq g n := by
  simp only [freq_integral,mul_sub]
  rw [intervalIntegral.integral_sub,smul_sub]
  · exact ((wave_continuous (-n)).mul hf).intervalIntegrable _ _
  exact ((wave_continuous (-n)).mul hg).intervalIntegrable _ _

end Heat.Helmholtz.Cyl
