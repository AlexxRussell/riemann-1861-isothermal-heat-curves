module

public import Heat.Helmholtz.CylinderCoordinates

@[expose] public section

/-! The direction and the affine coefficient are intrinsic to a nonconstant triple. -/

noncomputable section
namespace Heat.Helmholtz.Cylinder
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Fiber.Envelope (shear shear_ana shear_grad Coefficient factor_scalar scalar_profile open_label)

variable {B : Set Point} {x : Point} {a b c : Scalar} {μ ν σ k d k' d' : ℝ}

lemma no_fixed_gradient (h : Triple B a b c μ ν σ) (ho : IsOpen B) (hc : IsPreconnected B)
    (hx : x ∈ B) (hr : regular a b x) (hn : ¬ Constant B c) (u v : ℝ) :
    ¬ ∀ᶠ y in 𝓝 x, gradient c y = u • gradient a y + v • gradient b y := by
  intro hg
  have ha := Reg.eigen_analytic ho h.first
  have hb := Reg.eigen_analytic ho h.second
  have hw := Reg.eigen_analytic ho h.third
  let f (y : Point) := u*a y + v*b y + 0
  have hf (y) (hy : y ∈ B) : AnalyticAt ℝ f y :=
    ((analyticAt_const.mul (ha y hy)).add (analyticAt_const.mul (hb y hy))).add analyticAt_const
  have he : ∀ᶠ y in 𝓝 x, (c-f) y = (c-f) x := by
    apply constant_germ
    filter_upwards [ho.eventually_mem hx,hg] with y hy he
    refine ⟨(hw y hy).sub (hf y hy),fun t => ?_⟩
    have hp : gradient f y = u • gradient a y + v • gradient b y :=
      grad_affine (ha y hy).differentiableAt (hb y hy).differentiableAt u v 0
    change D t (fun z => c z - f z) y = 0
    rw [D_sub _ (hw y hy) (hf y hy),D_grad _ (hw y hy),D_grad _ (hf y hy),hp,he,sub_self]
  apply Fiber.no_affine h ho hc hx hr hn u v ((c-f) x)
  filter_upwards [he] with y hy
  simp only [Pi.sub_apply,f] at hy ⊢
  linear_combination hy

lemma uniqueness (h : Triple B a b c μ ν σ) (ho : IsOpen B) (hc : IsPreconnected B)
    (hx : x ∈ B) (hr : regular a b x) (hn : ¬ Constant B c)
    (he : Coefficient B a b c k d) (hf : Coefficient B a b c k' d') : k = k' ∧ d = d' := by
  have ha := Reg.eigen_analytic ho h.first
  have hb := Reg.eigen_analytic ho h.second
  have hw := Reg.eigen_analytic ho h.third
  by_cases hk : k = k'
  · subst k'
    exact ⟨rfl,Fiber.Envelope.coefficient_unique hx (ha _ hx) (hb _ hx) (hw _ hx) hr he hf⟩
  let u := (d' - d)/(k-k')
  exfalso
  apply no_fixed_gradient h ho hc hx hr hn u (d+k*u)
  filter_upwards [ho.eventually_mem hx,
    (anaTangent (ha _ hx) (hb _ hx)).continuousAt.eventually_ne hr] with y hy hr
  obtain ⟨t,ht⟩ := dependent (ha _ hy) (hb _ hy) (hw _ hy)
    (shear_nonzero (ha _ hy) (hb _ hy) hr k) (he _ hy)
  obtain ⟨s,hs⟩ := dependent (ha _ hy) (hb _ hy) (hw _ hy)
    (shear_nonzero (ha _ hy) (hb _ hy) hr k') (hf _ hy)
  obtain ⟨hs',hv⟩ := unique_coefficients hr (ht.symm.trans hs)
  subst s
  have ht' : t = u := by
    rw [show u = (d'-d)/(k-k') from rfl,eq_div_iff (sub_ne_zero.mpr hk)]
    linear_combination hv
  rwa [←ht']

end Heat.Helmholtz.Cylinder
