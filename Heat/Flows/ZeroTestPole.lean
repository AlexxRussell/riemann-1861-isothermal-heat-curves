module

public import Heat.Flows.Geometry
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace ZeroTest
open MeasureTheory
open scoped ENNReal ContDiff

variable {B D : Set Point} {p : Point} {r : ℝ} {T : Scalar}

/-- The extended value at zero is essential, including when every test
function vanishes on a set of positive measure. -/
def density (T : Scalar) (x : Point) : ℝ≥0∞ := (ENNReal.ofReal ((√(T x))^3))⁻¹

lemma inverse_cube (hr : 0 < r) :
    (∫⁻ x in Metric.ball (0:Point) r, ENNReal.ofReal ((‖x‖^3)⁻¹)) = ⊤ := by
  by_contra h
  have hh : IntegrableOn (fun x : Point => (‖x‖^3)⁻¹) (Metric.ball 0 r) := by
    apply (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
      (Eventually.of_forall fun x => by change (0:ℝ) ≤ (‖x‖^3)⁻¹; positivity)).mp h
  have hi := (integrableOn_fun_norm_addHaar (volume : Measure Point)
    (f := fun t => (t^3)⁻¹)).mp hh
  have hn : Module.finrank ℝ Point = 3 := by simp [Point]
  rw [hn] at hi
  have he : IntegrableOn (fun y : ℝ => y ^ (-1:ℝ)) (Ioo 0 r) := by
    apply hi.congr_fun _ measurableSet_Ioo
    intro y hy
    have hp : 0 < y := hy.1
    simp only [smul_eq_mul,Real.rpow_neg_one]
    norm_num
    field_simp
  exact (lt_irrefl (-1:ℝ)) ((intervalIntegral.integrableOn_Ioo_rpow_iff hr).mp he)


lemma dominates {C : ℝ} (hc : 0 < C) {x : Point}
    (h : √(T (x+p)) ≤ C*‖x‖) :
    ENNReal.ofReal ((‖x‖^3)⁻¹) ≤ ENNReal.ofReal (C^3) * density T (x+p) := by
  by_cases hz : √(T (x+p)) = 0
  · have hn := (ENNReal.ofReal_pos.mpr (pow_pos hc 3)).ne'
    simp [density,hz,hn]
  have ht := lt_of_le_of_ne (sqrt_nonneg _) (Ne.symm hz)
  have hx : 0 < ‖x‖ := pos_of_mul_pos_right (ht.trans_le h) hc.le
  have hh : (‖x‖^3)⁻¹ ≤ C^3 * ((√(T (x+p)))^3)⁻¹ := by
    rw [← div_eq_mul_inv,inv_eq_one_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    rw [one_mul,← mul_pow]
    exact pow_le_pow_left₀ ht.le h _
  rw [density,← ENNReal.ofReal_inv_of_pos (pow_pos ht _),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hh

theorem diverges (hD : MeasurableSet D) (hp : p ∈ interior D)
    {C : ℝ} (hc : 0 < C) (h : ∀ y ∈ D, √(T y) ≤ C*‖y-p‖) :
    (∫⁻ y in D, density T y) = ⊤ := by
  obtain ⟨r,hr,he⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  by_contra hn
  have hh : (∫⁻ y, ENNReal.ofReal (C^3) * D.indicator (density T) (y+p)) ≠ ⊤ := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_right_eq_self,
      lintegral_indicator hD]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hn
  apply hh
  apply top_unique
  rw [← inverse_cube hr,← lintegral_indicator measurableSet_ball]
  apply lintegral_mono
  intro x
  by_cases hx : x ∈ Metric.ball (0:Point) r
  · have hm : x+p ∈ D := he (by simpa [Metric.mem_ball,dist_eq_norm] using hx)
    simp only [indicator_of_mem hx,indicator_of_mem hm]
    apply dominates hc
    simpa using h _ hm
  rw [indicator_of_notMem hx]
  exact bot_le


lemma finite (hd : IsCompact D) (hc : ContinuousOn T D) (hp : ∀ x ∈ D, 0 < T x) :
    (∫⁻ x in D, density T x) < ⊤ := by
  have hpos (x : Point) (hx : x ∈ D) : 0 < (√(T x))^3 := pow_pos (sqrt_pos.mpr (hp x hx)) _
  have hi : IntegrableOn (fun x => ((√(T x))^3)⁻¹) D :=
    ((hc.sqrt.pow 3).inv₀ (fun x hx => (hpos x hx).ne')).integrableOn_compact hd
  have hh : (∫⁻ x in D, density T x) =
      ∫⁻ x in D, ENNReal.ofReal (((√(T x))^3)⁻¹) := by
    apply lintegral_congr_ae
    filter_upwards [self_mem_ae_restrict hd.measurableSet] with x hx
    exact (ENNReal.ofReal_inv_of_pos (hpos x hx)).symm
  rw [hh]
  exact lt_top_iff_ne_top.mpr ((lintegral_ofReal_ne_top_iff_integrable
    hi.aestronglyMeasurable (Eventually.of_forall fun x => by
      change (0:ℝ) ≤ ((√(T x))^3)⁻¹
      positivity)).mpr hi)

end ZeroTest
end Heat.Flows
