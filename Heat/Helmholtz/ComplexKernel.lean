module

public import Heat.Helmholtz.ComplexRadius

@[expose] public section

/-! Complex Newton kernels on compact source sets. The analytic inversion
takes place in the Banach algebra of continuous complex-valued functions. -/

noncomputable section
namespace Heat.Helmholtz.Taylor
open Flows Real Matrix Set Filter MeasureTheory Cyl
open scoped Topology ContDiff

open Reg
attribute [local instance] Measure.Subtype.measureSpace

variable {K : Set E} [CompactSpace K] {p v : Point} {z : ℂ}

def complexifyMap (a : C(K,ℝ)) : C(K,ℂ) :=
  ⟨fun y => a y,Complex.continuous_ofReal.comp a.continuous⟩

def radiusMap (K : Set E) (p : Point) : C(K,ℂ) :=
  ⟨fun y => radius (embed p) y.val,
    Complex.continuous_ofReal.comp ((smooth_radius _).continuous.comp continuous_subtypeVal)⟩

def coordDiff (K : Set E) (p : Point) (i : Fin 3) : C(K,ℂ) :=
  ⟨fun y => (y.val i.castSucc-p i:ℝ),Complex.continuous_ofReal.comp
    ((Reg.coord K i.castSucc).continuous.sub continuous_const)⟩

def mixedMap (K : Set E) (p v : Point) : C(K,ℂ) :=
  (v 0:ℂ) • coordDiff K p 0 + (v 1:ℂ) • coordDiff K p 1 + (v 2:ℂ) • coordDiff K p 2

def complexMap (K : Set E) (p v : Point) (z : ℂ) : C(K,ℂ) :=
  radiusMap K p - (2*z) • mixedMap K p v +
    (z^2 * (v ⬝ᵥ v : ℝ) : ℂ) • (1 : C(K,ℂ))

omit [CompactSpace K] in
lemma complexMap_value (p v : Point) (z : ℂ) (y : K) :
    complexMap K p v z y = quadratic p v y.val z := by
  simp [complexMap,radiusMap,mixedMap,coordDiff,quadratic,mixed,smul_eq_mul,mul_comm]

omit [CompactSpace K] in
lemma complexMap_unit (h : ∀ y ∈ K, v ⬝ᵥ v < radius (embed p) y) (hz : ‖z‖ ≤ 1) :
    IsUnit (complexMap K p v z) := by
  rw [ContinuousMap.isUnit_iff_forall_ne_zero]
  intro y
  rw [complexMap_value]
  exact quadratic_ne (h _ y.property) hz

lemma complexMap_analytic (K : Set E) [CompactSpace K] (p v : Point) (z : ℂ) :
    AnalyticAt ℂ (complexMap K p v) z := by
  apply ContDiffAt.analyticAt
  unfold complexMap
  fun_prop

lemma complexMap_continuous (K : Set E) [CompactSpace K] (p : Point) :
    Continuous (Function.uncurry (complexMap K p)) := by
  unfold Function.uncurry complexMap mixedMap
  simp only [dot₃]
  fun_prop

lemma complex_integrable (g : C(K,ℂ)) : Integrable g := by
  have : IsFiniteMeasure (MeasureTheory.volume : Measure K) := finite_volume _
  exact (integrable_const ‖g‖).mono' g.continuous.aestronglyMeasurable
    (Eventually.of_forall fun y => g.norm_coe_le_norm y)

def complexIntegral (K : Set E) [CompactSpace K] : C(K,ℂ) →L[ℂ] ℂ :=
  let L : C(K,ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun g => ∫ y, g y
      map_add' := fun f g => integral_add (complex_integrable f) (complex_integrable g)
      map_smul' := fun r f => integral_const_mul r (fun y => f y) }
  L.mkContinuous ((MeasureTheory.volume : Measure K).real univ) (by
    intro g
    have : IsFiniteMeasure (MeasureTheory.volume : Measure K) := finite_volume _
    rw [mul_comm]
    exact norm_integral_le_of_norm_le_const (Eventually.of_forall fun y => g.norm_coe_le_norm y))

def complexNewton (g : C(K,ℝ)) (p v : Point) (z : ℂ) :=
  ((-8*mass:ℝ)⁻¹ : ℂ) * complexIntegral K
    (complexifyMap g * Ring.inverse (complexMap K p v z))

lemma newton_analytic (g : C(K,ℝ))
    (h : ∀ y ∈ K, v ⬝ᵥ v < radius (embed p) y) (hz : ‖z‖ ≤ 1) :
    AnalyticAt ℂ (complexNewton g p v) z := by
  have hu := complexMap_unit h hz
  have ha : AnalyticAt ℂ Ring.inverse (complexMap K p v z) := analyticAt_inverse hu.unit
  have h₁ : AnalyticAt ℂ (fun _ : ℂ => complexifyMap g) z := analyticAt_const
  exact analyticAt_const.mul (((complexIntegral K).analyticAt _).comp
    (h₁.mul (ha.comp (complexMap_analytic K p v z))))

lemma newton_continuous (g : C(K,ℝ))
    (h : ∀ y ∈ K, v ⬝ᵥ v < radius (embed p) y) (hz : ‖z‖ ≤ 1) :
    ContinuousAt (Function.uncurry (complexNewton g p)) (v,z) := by
  have hu := complexMap_unit h hz
  have ha : AnalyticAt ℂ Ring.inverse (complexMap K p v z) := analyticAt_inverse hu.unit
  have he := ha.continuousAt.comp (f := Function.uncurry (complexMap K p)) (x := (v,z))
    (complexMap_continuous K p).continuousAt
  exact continuousAt_const.mul ((complexIntegral K).continuous.continuousAt.comp
    (continuousAt_const.mul he))

end Heat.Helmholtz.Taylor
