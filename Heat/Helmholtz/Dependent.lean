module

public import Heat.Helmholtz.Divergence

@[expose] public section

/-! A dependent nonconstant eigenpair with distinct parameters has a regular
patch on which the squared speed of the first mode depends only on that mode. -/

noncomputable section
namespace Heat.Helmholtz
open Flows Real Matrix Set Filter MeasureTheory
open scoped Topology ContDiff

variable {B : Set Point} {a b c : Scalar} {x : Point} {μ₁ μ₂ μ₃ : ℝ}

def speedSq (a : Scalar) (x : Point) := gradient a x ⬝ᵥ gradient a x

def labelSecond (a b : Scalar) := labelSlope a (labelSlope a b)

lemma dependent_basic (ho : IsOpen B) (hx : x ∈ B) (ha : AnalyticAt ℝ a x)
    (hb : AnalyticAt ℝ b x) (hn : gradient a x ≠ 0) (hd : ¬ Active B a b) : Depends a b x := by
  refine ⟨hb,?_⟩
  filter_upwards [ho.mem_nhds hx,hb.eventually_analyticAt,
    (anaGrad ha).continuousAt.eventually_ne hn] with y hy hy' hn' u hu
  have h : gradient a y ⨯₃ gradient b y = 0 := not_not.mp fun h' => hd ⟨y,hy,h'⟩
  obtain ⟨r,hr⟩ := parallel h hn'
  rw [D_grad u hy',hr,smul_dotProduct,hu,smul_zero]

lemma dependent_lap (h : Depends a b x) (ha : AnalyticAt ℝ a x) (hn : gradient a x ≠ 0) :
    laplacian b x =
      labelSecond a b x * speedSq a x + labelSlope a b x * laplacian a x := by
  rw [← divergence_grad h.ana, divergence_congr (h.grad_near ha hn),
    divergence_smul (h.slope ha hn).ana (anaGrad ha),divergence_grad ha,
    (h.slope ha hn).grad hn,smul_dotProduct,smul_eq_mul]
  rfl

lemma dependent_metric (ho : IsOpen B) (hx : x ∈ B) (ha : EigenOn B a μ₁)
    (hb : EigenOn B b μ₂) (hn : gradient a x ≠ 0) (hd : ¬ Active B a b)
    (hs : labelSecond a b x ≠ 0) : Depends a (speedSq a) x := by
  have ha' := Reg.eigen_analytic ho ha x hx
  have hb' := Reg.eigen_analytic ho hb x hx
  have h := dependent_basic ho hx ha' hb' hn hd
  have hr := h.slope ha' hn
  have hk := hr.slope ha' hn
  have hh := (((Depends.const a μ₂ x).mul h).sub
    (hr.mul ((Depends.const a μ₁ x).mul (Depends.self ha')))).div hk hs
  apply hh.cong
  filter_upwards [ho.mem_nhds hx,h.near,ha'.eventually_analyticAt,
    (anaGrad ha').continuousAt.eventually_ne hn, hk.ana.continuousAt.eventually_ne hs]
    with y hy hy' hya hyn hys
  have he := dependent_lap hy' hya hyn
  rw [ha.2 y hy,hb.2 y hy] at he
  change (μ₂ * b y - labelSlope a b y * (μ₁ * a y)) / labelSecond a b y = speedSq a y
  change labelSecond a b y ≠ 0 at hys
  rw [div_eq_iff hys,he,add_sub_cancel_right,mul_comm]

lemma non_affine_slope (ho : IsOpen B) (hc : IsPreconnected B) (hx : x ∈ B)
    (ha : EigenOn B a μ₁) (hb : EigenOn B b μ₂) (hn : gradient a x ≠ 0)
    (hd : ¬ Active B a b) (hμ : μ₁ ≠ μ₂) (hnb : ¬ Constant B b) :
    ∃ y ∈ B, gradient a y ≠ 0 ∧ labelSecond a b y ≠ 0 := by
  by_contra! h₀
  have ha' := Reg.eigen_analytic ho ha x hx
  have hb' := Reg.eigen_analytic ho hb x hx
  have h := dependent_basic ho hx ha' hb' hn hd
  have hr := h.slope ha' hn
  have hh := (ho.eventually_mem hx).and ((anaGrad ha').continuousAt.eventually_ne hn)
  have he : ∀ᶠ y in 𝓝 x, gradient (labelSlope a b) y = 0 := by
    filter_upwards [hh,hr.near] with y hy hy'
    have hz : labelSlope a (labelSlope a b) y = 0 := h₀ y hy.1 hy.2
    rw [hy'.grad hy.2,hz,zero_smul]
  have hk : ∀ᶠ y in 𝓝 x, labelSlope a b y = labelSlope a b x := by
    apply constant_germ
    filter_upwards [he,hr.ana.eventually_analyticAt] with y hy hy'
    exact ⟨hy',fun u => by rw [D_grad u hy',hy,zero_dotProduct]⟩
  have hm : (fun y => μ₂ * b y) =ᶠ[𝓝 x] fun y => (labelSlope a b x * μ₁) * a y := by
    filter_upwards [hh,h.near,ha'.eventually_analyticAt,hk] with y hy hy' ha'' hk'
    have hL := dependent_lap hy' ha'' hy.2
    rw [ha.2 y hy.1,hb.2 y hy.1,h₀ y hy.1 hy.2,hk',zero_mul,zero_add] at hL
    exact hL.trans (mul_assoc _ _ _).symm
  have hp := D_congr (gradient a x) hm
  rw [D_mul _ (a := fun _ => μ₂) analyticAt_const hb',
    D_mul _ (a := fun _ => labelSlope a b x * μ₁) analyticAt_const ha',
    D_const,D_const,D_grad _ hb',D_grad _ ha',h.grad hn,smul_dotProduct,
    smul_eq_mul,zero_mul,zero_mul,zero_add,zero_add] at hp
  have hzero : labelSlope a b x * (μ₁ - μ₂) * (gradient a x ⬝ᵥ gradient a x) = 0 := by
    linear_combination -hp
  have hz := (mul_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right
    (dot_ne hn))).resolve_right (sub_ne_zero.mpr hμ)
  apply hnb
  apply constant_scalar hc hx (Reg.eigen_analytic ho hb)
  filter_upwards [h.grad_near ha' hn,hk] with y hy hy'
  rw [hy,hy',hz,zero_smul]

theorem transnormal_patch (h : Triple B a b c μ₁ μ₂ μ₃) (ho : IsOpen B)
    (hc : IsPreconnected B) (hn : B.Nonempty) (hv : Varying B a b c) (hd : ¬ Active B a b) :
    ∃ x ∈ B, gradient a x ≠ 0 ∧ Depends a (speedSq a) x := by
  obtain ⟨x,hx,hx'⟩ := regular_value ho hc hn (Reg.eigen_analytic ho h.first) hv.1
  obtain ⟨y,hy,hy',hs⟩ := non_affine_slope ho hc hx h.first h.second hx' hd h.distinct.1 hv.2.1
  exact ⟨y,hy,hy',dependent_metric ho hy h.first h.second hy' hd hs⟩

end Heat.Helmholtz
