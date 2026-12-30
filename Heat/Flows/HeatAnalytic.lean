module

public import Heat.Flows.HeatIntegral
public import Mathlib.Analysis.SpecialFunctions.Exponential

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Thermal
open scoped NNReal ENNReal

open MeasureTheory
attribute [local instance] Measure.Subtype.measureSpace

section
variable {X : Type*} [TopologicalSpace X]

def coord (y : C(X,Point)) (i : Fin 3) : C(X,ℝ) :=
  ⟨fun z => y z i,(continuous_apply i).comp y.continuous⟩

def distMap (y : C(X,Point)) (x : Point) : C(X,ℝ) :=
  ∑ i, (coord y i - x i • (1 : C(X,ℝ)))^2

lemma distMap_value (y : C(X,Point)) (x : Point) (z : X) :
    distMap y x z = squareDist x (y z) := by
  simp [distMap,coord,squareDist,smul_eq_mul]

variable [CompactSpace X]

lemma distMap_analytic (y : C(X,Point)) (p : Point) :
    AnalyticAt ℝ (distMap y) p := by
  apply ContDiffAt.analyticAt
  unfold distMap
  fun_prop

lemma exp_value (f : C(X,ℝ)) (z : X) :
    NormedSpace.exp f z = exp (f z) := by
  let e : C(X,ℝ) →+* ℝ :=
    { toFun := fun g => g z
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.map_exp e (ContinuousMap.evalCLM ℝ z).continuous f

end

variable {v j : ℝ → Scalar} {p : Point} {δ a : ℝ} {K L : Set Point}


/-- At fixed lag the Gaussian average is real analytic in the spatial variable. -/
theorem Localized.analytic_average (h : Localized v j p δ K L) (ha : a ∈ Icc 0 δ) :
    AnalyticAt ℝ (fun x => average v x a) p := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp h.outer
  have : IsFiniteMeasure (volume : Measure K) := finite_volume _
  let Y : C(K,Point) := ⟨Subtype.val,continuous_subtypeVal⟩
  let A := fun x => -(rate a • distMap Y x)
  have hA : AnalyticAt ℝ A p :=
    ((show AnalyticAt ℝ (fun _ : Point => rate a) p from analyticAt_const).smul (distMap_analytic Y p)).neg
  let F := fun x => NormedSpace.exp (A x)
  have hF : AnalyticAt ℝ F p := (NormedSpace.exp_analytic _).comp hA
  let g : C(K,ℝ) := ⟨fun y => v a y.val * (a^3)⁻¹,
    ((h.cv.slice ha).comp continuous_subtypeVal).mul continuous_const⟩
  apply (analytic_integral hF g).congr
  refine Eventually.of_forall fun x => ?_
  unfold average
  have he : ∀ y : K, g y * F x y = v a y.val * kernel x a y.val := by
    intro y
    simp [F,A,g,kernel,exp_value,distMap_value,Y,smul_eq_mul,mul_comm,mul_assoc]
  simp_rw [he]
  exact compact_integral h.outer (fun y => v a y * kernel x a y)
    (fun y hy => by rw [(h.outside _ ha y hy).1,zero_mul])


lemma shell_separation (hc : IsCompact L) (hp : p ∉ L) :
    ∃ d : ℝ, 0 < d ∧ ∀ y ∈ L, 2*d ≤ squareDist p y := by
  by_cases hn : L.Nonempty
  · obtain ⟨z,hz,hm⟩ := hc.exists_isMinOn hn (dist_smooth p).continuous.continuousOn
    have he : p ≠ z := fun he => hp (he.symm ▸ hz)
    refine ⟨squareDist p z / 2,half_pos (squareDist_pos he),fun y hy => ?_⟩
    rw [mul_div_cancel₀ _ two_ne_zero]
    exact hm hy
  · exact ⟨1,one_pos,fun y hy => (hn ⟨y,hy⟩).elim⟩

def shellSpace (a : ℝ) (L : Set Point) : C(Cylinder a L, Point) :=
  ⟨fun z => z.2.val,continuous_subtypeVal.comp continuous_snd⟩

def shellTime (a : ℝ) (L : Set Point) : C(Cylinder a L, ℝ) :=
  ⟨fun z => z.1.val,continuous_subtypeVal.comp continuous_fst⟩

def shellData (h : Localized v j p δ K L) (ha : a ≤ δ) :
    C(Cylinder a L,ℝ) :=
  ⟨fun z => (1/2 : ℝ) * defect v j z.1.val z.2.val, by
    apply continuous_const.mul
    apply continuous_iff_continuousAt.mpr
    intro z
    exact (h.ch _ (Icc_subset_Icc_right ha z.1.property) z.2.val).comp
      (f := fun w : Cylinder a L => (w.1.val,w.2.val)) (by fun_prop)⟩

lemma Localized.reconstruct (h : Localized v j p δ K L) (ha : a ∈ Ioo 0 δ)
    {x : Point} (F : C(Cylinder a L,ℝ))
    (he : ∀ z, F z = weight z.1.val (squareDist x z.2.val)) :
    (∫ z, shellData h ha.2.le z * F z) = average v x a - v 0 x * mass := by
  let H := fun s y => (1/2 : ℝ)*(defect v j s y * weight s (squareDist x y))
  have he' : ∀ z, (shellData h ha.2.le * F) z = H z.1.val z.2.val := by
    intro z
    change shellData h ha.2.le z * F z = _
    rw [he]
    exact mul_assoc _ _ _
  have hh : ∀ s ∈ Icc 0 a, ∀ y, y ∉ L → H s y = 0 := by
    intro s hs y hy
    simp [H,h.off s (Icc_subset_Icc_right ha.2.le hs) y hy]
  obtain ⟨heq,hi⟩ := cylinder_formula ha.1.le h.shell _ H he' hh
  refine heq.trans ?_
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
    (f := average v x) (f' := flowDerivative v j x) ha.1
    (fun s hs => h.derivative x ⟨hs.1,hs.2.trans ha.2⟩) hi (h.limit x)
    (h.derivative x ha).continuousAt.continuousWithinAt


/-- The integrated error from the cutoff is analytic. The time integration
includes lag zero. Spatial separation of the shell is crucial here. -/
theorem Localized.analytic_defect (h : Localized v j p δ K L) (ha : a ∈ Ioo 0 δ) :
    AnalyticAt ℝ (fun x => average v x a - v 0 x * mass) p := by
  have : CompactSpace L := isCompact_iff_compactSpace.mp h.shell
  have : IsFiniteMeasure (volume : Measure L) := finite_volume _
  have : IsFiniteMeasure (volume : Measure (Icc (0:ℝ) a)) := finite_volume _
  obtain ⟨d,hd,hd'⟩ := shell_separation h.shell h.away
  have hl : ∀ z, 2*d ≤ distMap (shellSpace a L) p z := by
    intro z
    rw [distMap_value]
    exact hd' _ z.2.property
  obtain ⟨F,hF,he⟩ := kernel_germ (shellTime a L) hd
    (distMap_analytic (shellSpace a L) p) hl
  apply (analytic_integral hF (shellData h ha.2.le)).congr
  filter_upwards [he] with x hx
  apply h.reconstruct ha (F x)
  intro z
  rw [hx,distMap_value]
  rfl

theorem Localized.analytic (h : Localized v j p δ K L) : AnalyticAt ℝ (v 0) p := by
  have ha : δ/2 ∈ Ioo 0 δ := ⟨half_pos h.pos,half_lt_self h.pos⟩
  have h₁ := h.analytic_average (Ioo_subset_Icc_self ha)
  have h₂ := h.analytic_defect ha
  have h₃ : AnalyticAt ℝ (fun _ : Point => mass⁻¹) p := analyticAt_const
  apply ((h₁.sub h₂).mul h₃).congr
  refine Eventually.of_forall fun x => ?_
  simp only [Pi.mul_apply,Pi.sub_apply,sub_sub_cancel]
  exact mul_inv_cancel_right₀ mass_pos.ne' _

end Thermal
end Heat.Flows
