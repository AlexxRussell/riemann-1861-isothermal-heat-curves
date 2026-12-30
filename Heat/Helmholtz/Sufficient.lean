module

public import Heat.Helmholtz.ScaleLaplacian
public import Heat.Helmholtz.LineSeries

@[expose] public section

/-! The real Taylor radius test suffices for continuation of a Helmholtz
germ. The dilated Laplacian and the dilated series agree near the centre,
so their one-variable identity reaches every point of the open ball. -/

noncomputable section
namespace Heat.Helmholtz.Taylor
open Flows Real Matrix Set Filter MeasureTheory Cyl
open scoped Topology ContDiff

variable {P : Jets} {p x : Point} {μ R : ℝ} {f : Scalar}

lemma lap_transfer (h : Growth P R)
    (he : ∀ᶠ y in 𝓝 0, laplacian P.sum y = μ * P.sum y) (hx : x ∈ ball 0 R) :
    laplacian P.sum x = μ * P.sum x := by
  obtain ⟨s,hs,hv⟩ := dilate_more hx
  have hp : 0 < s := zero_lt_one.trans hs
  have h₁ : AnalyticOnNhd ℝ (fun t : ℝ => P.sum (t • x)) (Ioo (-s) s) := by
    apply line_analytic (a := fun n => piece P n x) hp
    intro t ht
    exact (h.values (hv t ht)).congr_fun fun n => (piece_scale P n t x).symm
  have h₂ : AnalyticOnNhd ℝ (fun t : ℝ => t^2 * laplacian P.sum (t • x)) (Ioo (-s) s) := by
    apply line_analytic (a := fun n => laplacian (piece P n) x) hp
    intro t ht
    exact ((h.laps (hv t ht)).mul_left (t^2)).congr_fun fun n => (lap_scale P n t x).symm
  have h₃ : AnalyticOnNhd ℝ (fun t : ℝ => t^2 * (μ * P.sum (t • x))) (Ioo (-s) s) :=
    fun _ h' => (analyticAt_id.pow 2).mul (analyticAt_const.mul (h₁ _ h'))
  have hh : (fun t : ℝ => t^2 * laplacian P.sum (t • x)) =ᶠ[𝓝 0]
      fun t : ℝ => t^2 * (μ * P.sum (t • x)) := by
    have hc : Tendsto (fun t : ℝ => t • x) (𝓝 0) (𝓝 0) := by
      simpa using (show ContinuousAt (fun t : ℝ => t • x) 0 by fun_prop).tendsto
    filter_upwards [hc.eventually he] with t ht
    rw [ht]
  have h₀ : 0 ∈ Ioo (-s) s := ⟨neg_lt_zero.mpr hp,hp⟩
  have h₄ : 1 ∈ Ioo (-s) s := ⟨by linarith,hs⟩
  simpa using h₂.eqOn_of_preconnected_of_eventuallyEq h₃ isPreconnected_Ioo h₀ hh h₄

lemma lap_translate (h : ContDiffAt ℝ 2 f (p+x)) :
    laplacian (fun y => f (p+y)) x = laplacian f (p+x) := by
  simpa using affine_lap (p:=p) (x:=x) (t:=1) (a:=f) (by simpa)

lemma lap_local (hP : HasFPowerSeriesAt f P p)
    (he : ∀ᶠ y in 𝓝 p, laplacian f y = μ * f y) :
    ∀ᶠ x in 𝓝 0, laplacian P.sum x = μ * P.sum x := by
  have hh : P.sum =ᶠ[𝓝 0] fun y => f (p+y) :=
    hP.eventually_hasSum.mono fun _ hy => hy.tsum_eq
  have hc : Tendsto (fun y => p+y) (𝓝 0) (𝓝 p) := by
    simpa using (show ContinuousAt (fun y => p+y) 0 by fun_prop).tendsto
  filter_upwards [eventually_eventually_nhds.mpr hh,hc.eventually he,
    hc.eventually hP.analyticAt.eventually_analyticAt] with y h₁ h₂ h₃
  rw [lap_eq h₁,lap_translate h₃.contDiffAt,h₂,h₁.self_of_nhds]

def extension (p : Point) (P : Jets) : Scalar := fun x => P.sum (-p+x)

lemma extension_germ (hP : HasFPowerSeriesAt f P p) : extension p P =ᶠ[𝓝 p] f := by
  filter_upwards [hP.eventually_hasSum_sub] with x hx
  rw [extension,neg_add_eq_sub]
  exact hx.tsum_eq

lemma translated_mem (hx : x ∈ ball p R) : -p+x ∈ ball 0 R := by
  simpa [ball,sub_eq_add_neg,add_comm] using hx

theorem sufficient (hP : HasFPowerSeriesAt f P p) (h : Growth P R)
    (he : ∀ᶠ y in 𝓝 p, laplacian f y = μ * f y) :
    EigenOn (ball p R) (extension p P) μ ∧ extension p P =ᶠ[𝓝 p] f := by
  refine ⟨⟨?_,fun x hx => ?_⟩,extension_germ hP⟩
  · intro x hx
    exact ((h.smooth (translated_mem hx)).comp x
      (f := fun y => -p+y) (by fun_prop)).contDiffWithinAt
  unfold extension
  rw [lap_translate (h.smooth (translated_mem hx))]
  exact lap_transfer h (lap_local hP he) (translated_mem hx)

end Heat.Helmholtz.Taylor
