module

public import Heat.Flows.HeatDerivative
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Thermal
open scoped NNReal ENNReal

open MeasureTheory
attribute [local instance] Measure.Subtype.measureSpace


lemma finite_volume {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasureSpace X] [BorelSpace X] [IsFiniteMeasureOnCompacts (volume : Measure X)]
    (K : Set X) [CompactSpace K] : IsFiniteMeasure (volume : Measure K) := by
  have hc : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  constructor
  rw [← volume_image_subtypeVal hc.measurableSet,image_univ,Subtype.range_coe]
  exact hc.measure_lt_top

section
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasureSpace X] [OpensMeasurableSpace X] [IsFiniteMeasure (volume : Measure X)]

lemma cm_integrable (g : C(X,ℝ)) : Integrable g :=
  (integrable_const ‖g‖).mono' g.continuous.aestronglyMeasurable
    (Eventually.of_forall fun z => g.norm_coe_le_norm z)

/-- Integration as a continuous linear map, also for the product of a
closed time interval and a compact shell. -/
def integrate (X : Type*) [TopologicalSpace X] [CompactSpace X]
    [MeasureSpace X] [OpensMeasurableSpace X] [IsFiniteMeasure (volume : Measure X)] :
    C(X,ℝ) →L[ℝ] ℝ :=
  let L : C(X,ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun g => ∫ y, g y
      map_add' := fun f g => integral_add (cm_integrable f) (cm_integrable g)
      map_smul' := fun r f => integral_const_mul r (fun y => f y) }
  L.mkContinuous ((volume : Measure X).real univ) (by
    intro g
    rw [mul_comm]
    exact norm_integral_le_of_norm_le_const (Eventually.of_forall fun y => g.norm_coe_le_norm y))

lemma analytic_integral {F : Point → C(X,ℝ)} {p : Point}
    (hF : AnalyticAt ℝ F p) (g : C(X,ℝ)) :
    AnalyticAt ℝ (fun x => ∫ y, g y * F x y) p := by
  have hg : AnalyticAt ℝ (fun _ : Point => g) p := analyticAt_const
  exact ((integrate X).analyticAt _).comp (hg.mul hF)
end

lemma compact_integral {L : Set Point} (hc : IsCompact L) (f : Scalar)
    (hf : ∀ y, y ∉ L → f y = 0) :
    (∫ y : L, f y.val) = ∫ y, f y := by
  rw [integral_subtype hc.measurableSet f]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero hf

abbrev Cylinder (a : ℝ) (L : Set Point) := (↥(Icc (0:ℝ) a) × ↥L)

/-- Convert a continuous integrand on a compact cylinder to the iterated
integral in the fundamental theorem of calculus. -/
theorem cylinder_formula {L : Set Point} {a : ℝ} (ha : 0 ≤ a) (hc : IsCompact L)
    (F : C(Cylinder a L,ℝ)) (H : ℝ → Scalar)
    (hF : ∀ z, F z = H z.1.val z.2.val)
    (hH : ∀ s ∈ Icc 0 a, ∀ y, y ∉ L → H s y = 0) :
    (∫ z, F z) = (∫ s in 0..a, ∫ y, H s y) ∧
      IntervalIntegrable (fun s => ∫ y, H s y) volume 0 a := by
  have : CompactSpace L := isCompact_iff_compactSpace.mp hc
  have : IsFiniteMeasure (volume : Measure L) := finite_volume _
  have : IsFiniteMeasure (volume : Measure (Icc (0:ℝ) a)) := finite_volume _
  have hfi := cm_integrable F
  have he : (fun s : Icc (0:ℝ) a => ∫ y : L, F (s,y)) =
      (fun s : Icc (0:ℝ) a => ∫ y, H s.val y) := by
    funext s
    simp_rw [hF]
    exact compact_integral hc _ (hH _ s.property)
  constructor
  · refine (integral_prod _ hfi).trans ?_
    rw [he,integral_subtype measurableSet_Icc (fun s => ∫ y, H s y),
      integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le ha]
  · apply ContinuousOn.intervalIntegrable_of_Icc ha
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun s : Icc (0:ℝ) a => ∫ y, H s.val y)
    rw [← he]
    exact (integrate L).continuous.comp F.curry.continuous

end Thermal
end Heat.Flows
