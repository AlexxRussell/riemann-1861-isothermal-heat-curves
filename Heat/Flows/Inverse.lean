module

public import Heat.Flows.Relations
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Topology.LocallyConstant.Basic

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


variable {a b : Scalar} {p : Point} {B : Set Point}

theorem derivative_dot (ha : DifferentiableAt ℝ a p) (v : Point) :
    fderiv ℝ a p v = gradient a p ⬝ᵥ v := by
  have he : v 0 • (Pi.single 0 1 : Point) + v 1 • (Pi.single 1 1 : Point) +
      v 2 • (Pi.single 2 1 : Point) = v := by
    funext i
    fin_cases i <;> simp
  have h (i : Fin 3) : fderiv ℝ a p (Pi.single i 1) = gradient a p i :=
    (partial_at ha i).deriv.symm
  calc
    _ = fderiv ℝ a p (v 0 • (Pi.single 0 1 : Point) + v 1 • (Pi.single 1 1 : Point) +
        v 2 • (Pi.single 2 1 : Point)) := congrArg _ he.symm
    _ = _ := by rw [dot₃]; simp only [map_add,map_smul,smul_eq_mul,h]; ring

def chart (a b : Scalar) (p : Point) : Point := ![a p,b p,p 2]

lemma chart_smooth (ha : ContDiffAt ℝ 2 a p) (hb : ContDiffAt ℝ 2 b p) :
    ContDiffAt ℝ 2 (chart a b) p := by
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · exact ha
  · exact hb
  · change ContDiffAt ℝ 2 (fun x : Point => x 2) p
    fun_prop

lemma chart_deriv (ha : ContDiffAt ℝ 2 a p) (hb : ContDiffAt ℝ 2 b p) (v : Point) :
    fderiv ℝ (chart a b) p v = ![gradient a p ⬝ᵥ v,gradient b p ⬝ᵥ v,v 2] := by
  have hd := ((chart_smooth ha hb).differentiableAt (by decide)).hasFDerivAt
  have h (i : Fin 3) :
      fderiv ℝ (fun x => chart a b x i) p v = fderiv ℝ (chart a b) p v i :=
    by
      have hi := ((hasFDerivAt_apply (𝕜 := ℝ) i (chart a b p)).comp p hd).fderiv
      simp only [Function.comp_def] at hi
      exact congrArg (fun L : Point →L[ℝ] ℝ => L v) hi
  funext i
  rw [← h i]
  fin_cases i
  · exact derivative_dot (ha.differentiableAt (by decide)) v
  · exact derivative_dot (hb.differentiableAt (by decide)) v
  · change fderiv ℝ (fun p : Point => p 2) p v = v 2
    rw [(hasFDerivAt_apply (𝕜 := ℝ) 2 p).fderiv]
    rfl

lemma chart_invertible (ha : ContDiffAt ℝ 2 a p) (hb : ContDiffAt ℝ 2 b p)
    (hr : (gradient a p ⨯₃ gradient b p) 2 ≠ 0) :
    ∃ L : Point ≃L[ℝ] Point, HasFDerivAt (chart a b) (L : Point →L[ℝ] Point) p := by
  let d := fderiv ℝ (chart a b) p
  have hk : LinearMap.ker d.toLinearMap = ⊥ := by
    apply eq_bot_iff.mpr
    intro v hv
    change fderiv ℝ (chart a b) p v = 0 at hv
    rw [chart_deriv ha hb] at hv
    have h₀ : gradient a p ⬝ᵥ v = 0 := congrFun hv 0
    have h₁ : gradient b p ⬝ᵥ v = 0 := congrFun hv 1
    have h₂ : v 2 = 0 := congrFun hv 2
    rw [dot₃,h₂,mul_zero,add_zero] at h₀ h₁
    have hd : gradient a p 0 * gradient b p 1 - gradient a p 1 * gradient b p 0 ≠ 0 := by
      simpa only [cross_apply,Matrix.cons_val] using hr
    change v = 0
    funext i
    fin_cases i
    · change v 0 = 0
      apply mul_left_cancel₀ hd
      linear_combination gradient b p 1 * h₀ - gradient a p 1 * h₁
    · change v 1 = 0
      apply mul_left_cancel₀ hd
      linear_combination gradient a p 0 * h₁ - gradient b p 0 * h₀
    · exact h₂
  have hs : LinearMap.range d.toLinearMap = ⊤ :=
    LinearMap.range_eq_top.mpr (LinearMap.surjective_of_injective (LinearMap.ker_eq_bot.mp hk))
  exact ⟨ContinuousLinearEquiv.ofBijective d hk hs,
    ((chart_smooth ha hb).differentiableAt (by decide)).hasFDerivAt⟩

theorem chart_locally_injective (ha : ContDiffAt ℝ 2 a p) (hb : ContDiffAt ℝ 2 b p)
    (hr : (gradient a p ⨯₃ gradient b p) 2 ≠ 0) :
    ∃ U ∈ 𝓝 p, InjOn (chart a b) U := by
  obtain ⟨L,hL⟩ := chart_invertible ha hb hr
  have hf := chart_smooth ha hb
  let e := hf.toOpenPartialHomeomorph _ hL (by decide)
  exact ⟨e.source,e.open_source.mem_nhds (hf.mem_toOpenPartialHomeomorph_source hL (by decide)),
    e.injOn⟩

/-- If all three label data are independent of the last coordinate, the
inverse function theorem makes them constant on each connected fibre arc. -/
theorem vertical_basic {V : Type*} {g : Point → V}
    (ha : ∀ p ∈ B, ContDiffAt ℝ 2 a p) (hb : ∀ p ∈ B, ContDiffAt ℝ 2 b p)
    (hr : ∀ p ∈ B, (gradient a p ⨯₃ gradient b p) 2 ≠ 0)
    (hv : ∀ p : Point, ∀ t : ℝ,
      a ![p 0,p 1,t] = a p ∧ b ![p 0,p 1,t] = b p ∧ g ![p 0,p 1,t] = g p) :
    basicOnArcs a b B g := by
  intro p _
  let s := connectedComponentIn (fibre a b B p) p
  have : PreconnectedSpace s := isPreconnected_iff_preconnectedSpace.mp
    isPreconnected_connectedComponentIn
  have H : IsLocallyConstant (fun y : s => g y) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    have hx : x.val ∈ fibre a b B p := connectedComponentIn_subset _ _ x.property
    obtain ⟨U,hU,hinj⟩ := chart_locally_injective (ha _ hx.1) (hb _ hx.1) (hr _ hx.1)
    let f (y : s) : Point := ![x.val 0,x.val 1,y.val 2]
    have he : f x = x.val := by
      funext i
      fin_cases i <;> rfl
    have hf : Continuous f := by
      apply continuous_pi
      intro i
      fin_cases i
      · exact continuous_const
      · exact continuous_const
      · change Continuous (fun y : s => y.val 2)
        exact (continuous_apply 2 : Continuous (fun q : Point => q 2)).comp continuous_subtypeVal
    have hy : ∀ᶠ y in 𝓝 x, f y ∈ U := hf.continuousAt (by rwa [he])
    filter_upwards [hy,continuous_subtypeVal.continuousAt hU] with y hfy hy'
    have hq : y.val ∈ fibre a b B p := connectedComponentIn_subset _ _ y.property
    obtain ⟨h₁,h₂,h₃⟩ := hv x.val (y.val 2)
    have heq : f y = y.val := by
      apply hinj hfy hy'
      change ![a ![x.val 0,x.val 1,y.val 2],b ![x.val 0,x.val 1,y.val 2],y.val 2] =
        ![a y.val,b y.val,y.val 2]
      rw [h₁,h₂,hx.2.1,hx.2.2,hq.2.1,hq.2.2]
    exact (congrArg g heq.symm).trans h₃
  exact fun x hx y hy => H.apply_eq_of_preconnectedSpace ⟨x,hx⟩ ⟨y,hy⟩

end Heat.Flows
