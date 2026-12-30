module

public import Heat.Helmholtz.Limit
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

/-! Parameter-dependent integration on a compact set. The squared
distance is polynomial with values in the Banach algebra of continuous
functions. Inversion is analytic at its units. -/

noncomputable section
namespace Heat.Helmholtz.Reg
open Flows Real Matrix Set Filter MeasureTheory
open scoped Topology ContDiff


attribute [local instance] Measure.Subtype.measureSpace

variable {K : Set E} [CompactSpace K]

lemma compact_set : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance

lemma finite_volume (K : Set E) [CompactSpace K] : IsFiniteMeasure (volume : Measure K) := by
  have hc : IsCompact K := compact_set
  constructor
  rw [← volume_image_subtypeVal hc.measurableSet,image_univ,Subtype.range_coe]
  exact hc.measure_lt_top

lemma cm_integrable (g : C(K,ℝ)) : Integrable g := by
  have : IsFiniteMeasure (volume : Measure K) := finite_volume _
  exact (integrable_const ‖g‖).mono' g.continuous.aestronglyMeasurable
    (Eventually.of_forall fun z => g.norm_coe_le_norm z)

def integrate (K : Set E) [CompactSpace K] : C(K,ℝ) →L[ℝ] ℝ :=
  let L : C(K,ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun g => ∫ y, g y
      map_add' := fun f g => integral_add (cm_integrable f) (cm_integrable g)
      map_smul' := fun r f => integral_const_mul r (fun y => f y) }
  L.mkContinuous ((volume : Measure K).real univ) (by
    intro g
    have : IsFiniteMeasure (volume : Measure K) := finite_volume _
    rw [mul_comm]
    exact norm_integral_le_of_norm_le_const (Eventually.of_forall fun y => g.norm_coe_le_norm y))

def coord (K : Set E) (i : Fin 4) : C(K,ℝ) :=
  ⟨fun y => y.val i,(continuous_apply i).comp continuous_subtypeVal⟩

def distMap (K : Set E) (z : E × ℝ) : C(K,ℝ) :=
  z.2^2 • (1 : C(K,ℝ)) + ∑ i, (coord K i - z.1 i • (1 : C(K,ℝ)))^2

omit [CompactSpace K] in
lemma distMap_value (z : E × ℝ) (y : K) :
    distMap K z y = denom z.1 z.2 y.val := by
  simp [distMap,denom,radius,coord,smul_eq_mul]

lemma distMap_analytic (z : E × ℝ) : AnalyticAt ℝ (distMap K) z := by
  apply ContDiffAt.analyticAt
  unfold distMap
  fun_prop

omit [CompactSpace K] in
lemma distMap_unit {x : E} (hx : x ∉ K) (ε : ℝ) : IsUnit (distMap K (x,ε)) := by
  rw [ContinuousMap.isUnit_iff_forall_ne_zero]
  intro y
  rw [distMap_value]
  have hy : x ≠ y.val := by rintro rfl;exact hx y.property
  exact (add_pos_of_nonneg_of_pos (sq_nonneg _) (radius_pos hy)).ne'

omit [CompactSpace K] in
lemma kernel_map {x : E} (hx : x ∉ K) (ε : ℝ) (y : K) :
    Ring.inverse (distMap K (x,ε)) y = kernel x ε y.val := by
  have he := congrArg (fun h : C(K,ℝ) => h y)
    (Ring.mul_inverse_cancel _ (distMap_unit hx ε))
  change distMap K (x,ε) y * Ring.inverse (distMap K (x,ε)) y = 1 at he
  rw [distMap_value] at he
  exact (eq_inv_of_mul_eq_one_right he)

def integralKernel (g : C(K,ℝ)) (z : E × ℝ) :=
  integrate K (g * Ring.inverse (distMap K z))

theorem integral_analytic (g : C(K,ℝ)) {x : E} (hx : x ∉ K) :
    AnalyticAt ℝ (integralKernel g) (x,0) := by
  have hu := distMap_unit hx 0
  have ha : AnalyticAt ℝ Ring.inverse (distMap K (x,0)) := analyticAt_inverse hu.unit
  have h₁ : AnalyticAt ℝ (fun _ : E × ℝ => g) (x,0) := analyticAt_const
  exact ((integrate K).analyticAt _).comp
    (h₁.mul (ha.comp (distMap_analytic (x,0))))

def restrictMap (K : Set E) {f : Field} (hf : Continuous f) : C(K,ℝ) :=
  ⟨fun y => f y.val,hf.comp continuous_subtypeVal⟩

lemma integral_formula {f : Field} (hf : Continuous f) (hc : tsupport f ⊆ K)
    {x : E} (hx : x ∉ K) (ε : ℝ) :
    integralKernel (restrictMap K hf) (x,ε) = ∫ y, f y * kernel x ε y := by
  calc
    _ = ∫ y : K, f y.val * kernel x ε y.val := by
      change (∫ y : K, f y.val * Ring.inverse (distMap K (x,ε)) y) = _
      simp_rw [kernel_map hx ε]
    _ = ∫ y in K, f y * kernel x ε y :=
      integral_subtype compact_set.measurableSet (fun y => f y * kernel x ε y)
    _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun y hy => by rw [image_eq_zero_of_notMem_tsupport (mt (@hc y) hy),zero_mul])

end Heat.Helmholtz.Reg
