module

public import Heat.Flows.HeatCutoff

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
variable {T X : Type*} [TopologicalSpace T] [TopologicalSpace X]
  [CompactSpace T] [CompactSpace X]
  [MeasureSpace X] [OpensMeasurableSpace X] [IsFiniteMeasure (volume : Measure X)]

/-- All times use the same spatial kernel. The parameter dependence
of the data only enters through this bounded linear map. -/
def integrateAll (g : C(T,C(X,ℝ))) : C(X,ℝ) →L[ℝ] C(T,ℝ) :=
  let L : C(X,ℝ) →ₗ[ℝ] C(T,ℝ) :=
    { toFun := fun F => ⟨fun t => integrate X (g t * F),
         (integrate X).continuous.comp (g.continuous.mul continuous_const)⟩
      map_add' := fun u v => by
        ext t
        change integrate X (g t * (u+v)) = integrate X (g t * u) + integrate X (g t * v)
        rw [mul_add,map_add]
      map_smul' := fun r f => by
        ext t
        change integrate X (g t * (r • f)) = r • integrate X (g t * f)
        rw [mul_smul_comm,map_smul] }
  L.mkContinuous (‖integrate X‖ * ‖g‖) (by
    intro f
    rw [mul_assoc]
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro t
    change ‖integrate X (g t * f)‖ ≤ ‖integrate X‖ * (‖g‖ * ‖f‖)
    exact (integrate X).le_opNorm_of_le ((norm_mul_le (g t) f).trans
        (mul_le_mul_of_nonneg_right (g.norm_coe_le_norm t) (norm_nonneg f))))

theorem family_integral {F : Point → C(X,ℝ)} {p : Point}
    (hF : AnalyticAt ℝ F p) (g : C(T × X,ℝ)) :
    ∃ A : Point → C(T,ℝ), AnalyticAt ℝ A p ∧
      ∀ x t, A x t = ∫ y : X, g (t,y) * F x y :=
  ⟨integrateAll g.curry ∘ F, ((integrateAll g.curry).analyticAt _).comp hF,
    fun _ _ => rfl⟩

end

variable {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {v j : T → ℝ → Scalar} {p : Point} {δ a : ℝ} {K L : Set Point}

def JointData (v : T → ℝ → Scalar) (δ : ℝ) :=
  ∀ (t : T), ∀ s ∈ Icc 0 δ, ∀ y,
    ContinuousAt (fun z : T × ℝ × Point => v z.1 z.2.1 z.2.2) (t,s,y)

theorem family_average (hc : IsCompact K) (h : ∀ t, Localized (v t) (j t) p δ K L)
    (ha : a ∈ Icc 0 δ) (hv : JointData v δ) :
    ∃ A : Point → C(T,ℝ), AnalyticAt ℝ A p ∧ ∀ x t, A x t = average (v t) x a := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hc
  have : IsFiniteMeasure (volume : Measure K) := finite_volume _
  let Y : C(K,Point) := ⟨Subtype.val,continuous_subtypeVal⟩
  let D := fun x => -(rate a • distMap Y x)
  have hD : AnalyticAt ℝ D p :=
    ((show AnalyticAt ℝ (fun _ : Point => rate a) p from analyticAt_const).smul
      (distMap_analytic Y p)).neg
  let F := fun x => NormedSpace.exp (D x)
  have hF : AnalyticAt ℝ F p := (NormedSpace.exp_analytic _).comp hD
  let g : C(T × K,ℝ) := ⟨fun z => v z.1 a z.2.val * (a^3)⁻¹,by
    apply Continuous.mul _ continuous_const
    apply continuous_iff_continuousAt.mpr
    intro z
    exact (hv z.1 _ ha z.2.val).comp (f := fun w : T × K => (w.1,a,w.2.val)) (by fun_prop)⟩
  obtain ⟨A,hA,heA⟩ := family_integral hF g
  refine ⟨A,hA,fun x t => ?_⟩
  rw [heA]
  have he : ∀ y : K, g (t,y) * F x y = v t a y.val * kernel x a y.val := by
    intro y
    simp [F,D,g,kernel,exp_value,distMap_value,Y,smul_eq_mul,mul_comm,mul_assoc]
  simp_rw [he]
  exact compact_integral hc (fun y => v t a y * kernel x a y)
    (fun y hy => by rw [((h t).outside _ ha y hy).1,zero_mul])


theorem family_defect [Nonempty T] (h : ∀ t, Localized (v t) (j t) p δ K L)
    (ha : a ∈ Ioo 0 δ) (hd : JointData (fun t => defect (v t) (j t)) δ) :
    ∃ A : Point → C(T,ℝ), AnalyticAt ℝ A p ∧
      ∀ᶠ x in 𝓝 p, ∀ t, A x t = average (v t) x a - v t 0 x * mass := by
  obtain ⟨t₀⟩ := ‹Nonempty T›
  have h₀ := h t₀
  have : CompactSpace L := isCompact_iff_compactSpace.mp h₀.shell
  have : IsFiniteMeasure (volume : Measure L) := finite_volume _
  have : IsFiniteMeasure (volume : Measure (Icc (0:ℝ) a)) := finite_volume _
  obtain ⟨d,hpos,hd'⟩ := shell_separation h₀.shell h₀.away
  have hl : ∀ z, 2*d ≤ distMap (shellSpace a L) p z := by
    intro z
    rw [distMap_value]
    exact hd' _ z.2.property
  obtain ⟨F,hF,he⟩ := kernel_germ (shellTime a L) hpos
    (distMap_analytic (shellSpace a L) p) hl
  let g : C(T × Cylinder a L,ℝ) := ⟨fun z =>
    (1/2 : ℝ) * defect (v z.1) (j z.1) z.2.1.val z.2.2.val,by
      apply continuous_const.mul
      apply continuous_iff_continuousAt.mpr
      intro z
      exact (hd z.1 _ (Icc_subset_Icc_right ha.2.le z.2.1.property) z.2.2.val).comp
        (f := fun w : T × Cylinder a L => (w.1,w.2.1.val,w.2.2.val)) (by fun_prop)⟩
  obtain ⟨A,hA,heA⟩ := family_integral hF g
  refine ⟨A,hA,?_⟩
  filter_upwards [he] with x hx t
  rw [heA]
  apply (h t).reconstruct ha (F x)
  intro z
  rw [hx,distMap_value]
  rfl

theorem family_analytic [Nonempty T] (h : ∀ t, Localized (v t) (j t) p δ K L)
    (hv : JointData v δ) (hd : JointData (fun t => defect (v t) (j t)) δ) :
    ∃ F : Point → C(T,ℝ), AnalyticAt ℝ F p ∧ ∀ᶠ x in 𝓝 p, ∀ t, F x t = v t 0 x := by
  obtain ⟨t₀⟩ := ‹Nonempty T›
  have ha : δ/2 ∈ Ioo 0 δ := ⟨half_pos (h t₀).pos,half_lt_self (h t₀).pos⟩
  obtain ⟨A,hA,he⟩ := family_average (h t₀).outer h (Ioo_subset_Icc_self ha) hv
  obtain ⟨D,hD,heD⟩ := family_defect h ha hd
  have hw : AnalyticAt ℝ (fun _ : Point => mass⁻¹) p := analyticAt_const
  refine ⟨fun x => mass⁻¹ • (A x-D x),hw.smul (hA.sub hD),?_⟩
  filter_upwards [heD] with x hx t
  change mass⁻¹ * (A x t - D x t) = _
  rw [he,hx,sub_sub_cancel]
  rw [mul_comm,mul_inv_cancel_right₀ mass_pos.ne']

end Thermal
end Heat.Flows
