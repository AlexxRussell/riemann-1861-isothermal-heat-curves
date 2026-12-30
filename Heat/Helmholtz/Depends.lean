module

public import Heat.Helmholtz.Rigidity
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-! Scalars constant along every direction perpendicular to a given gradient.
When the reference gradient is nonzero, taking the derivative in that
label preserves this property. -/

noncomputable section
namespace Heat.Helmholtz
open Flows Real Matrix Set Filter MeasureTheory
open scoped Topology ContDiff

variable {a b f g : Scalar} {x u v : Point}

lemma dot_ne (hu : u ≠ 0) : u ⬝ᵥ u ≠ 0 := mt dotProduct_self_eq_zero.mp hu

lemma dot_pos (hu : u ≠ 0) : 0 < u ⬝ᵥ u := by
  have h : 0 ≤ u ⬝ᵥ u := by
    simp only [dot₃]
    nlinarith [sq_nonneg (u 0),sq_nonneg (u 1),sq_nonneg (u 2)]
  exact h.lt_of_ne (dot_ne hu).symm

lemma perpendicular_span (hu : u ≠ 0) (h : ∀ z, u ⬝ᵥ z = 0 → v ⬝ᵥ z = 0) :
    v = ((v ⬝ᵥ u) / (u ⬝ᵥ u)) • u := by
  have he : u ⨯₃ v = 0 := by
    apply dotProduct_eq
    intro w
    rw [zero_dotProduct,dotProduct_comm,triple_product_permutation w u v,
      triple_product_permutation u v w]
    exact h _ (dot_cross_self _ _)
  obtain ⟨r,hr⟩ := parallel he hu
  rw [hr,smul_dotProduct,smul_eq_mul,mul_div_cancel_right₀ _ (dot_ne hu)]

lemma anaSqrt (h : AnalyticAt ℝ f x) (hn : f x ≠ 0) :
    AnalyticAt ℝ (fun y => √(f y)) x := (h.contDiffAt.sqrt hn).analyticAt

lemma D_sqrt (u : Point) (h : AnalyticAt ℝ f x) (hn : f x ≠ 0) :
    D u (fun y => √(f y)) x = D u f x / (2 * √(f x)) :=
  (D_line u (anaSqrt h hn)).unique
    (((D_line u h).sqrt (by simpa)).congr_deriv (by simp))

lemma anaInv (h : AnalyticAt ℝ f x) (hn : f x ≠ 0) :
    AnalyticAt ℝ (fun y => (f y)⁻¹) x := h.inv hn

lemma D_inv (u : Point) (h : AnalyticAt ℝ f x) (hn : f x ≠ 0) :
    D u (fun y => (f y)⁻¹) x = -(D u f x) / f x ^ 2 := by
  have hh := D_div u (a := fun _ => 1) analyticAt_const h hn
  simpa only [one_div,D_const,zero_mul,one_mul,zero_sub] using hh

def labelSlope (a f : Scalar) (x : Point) :=
  (gradient f x ⬝ᵥ gradient a x) / (gradient a x ⬝ᵥ gradient a x)

lemma anaLabelSlope (ha : AnalyticAt ℝ a x) (hf : AnalyticAt ℝ f x) (hn : gradient a x ≠ 0) :
    AnalyticAt ℝ (labelSlope a f) x :=
  anaDiv (anaDot (anaGrad hf) (anaGrad ha)) (anaDot (anaGrad ha) (anaGrad ha)) (dot_ne hn)

structure Depends (a f : Scalar) (x : Point) : Prop where
  ana : AnalyticAt ℝ f x
  perp : ∀ᶠ y in 𝓝 x, ∀ u : Point, gradient a y ⬝ᵥ u = 0 → D u f y = 0

namespace Depends

lemma near (h : Depends a f x) : ∀ᶠ y in 𝓝 x, Depends a f y := by
  filter_upwards [h.ana.eventually_analyticAt,eventually_eventually_nhds.mpr h.perp] with y hy hy'
  exact ⟨hy,hy'⟩

lemma cong (h : Depends a f x) (he : f =ᶠ[𝓝 x] g) : Depends a g x := by
  refine ⟨h.ana.congr he,?_⟩
  filter_upwards [h.perp,eventually_eventually_nhds.mpr he] with y hy hy' u hu
  exact (D_congr u (show f =ᶠ[𝓝 y] g from hy')).symm.trans (hy _ hu)

lemma const (a : Scalar) (r : ℝ) (x : Point) : Depends a (fun _ => r) x :=
  ⟨analyticAt_const,Eventually.of_forall fun _ u _ => D_const u _ _⟩

lemma self (h : AnalyticAt ℝ a x) : Depends a a x :=
  ⟨h,h.eventually_analyticAt.mono fun _ hy u hu => (D_grad u hy).trans hu⟩

lemma sub (h : Depends a f x) (k : Depends a g x) : Depends a (fun y => f y - g y) x := by
  refine ⟨anaSub h.ana k.ana,?_⟩
  filter_upwards [h.near,k.near] with y hy hy' u hu
  rw [D_sub u hy.ana hy'.ana,hy.perp.self_of_nhds u hu,hy'.perp.self_of_nhds u hu,sub_zero]

lemma add (h : Depends a f x) (k : Depends a g x) : Depends a (fun y => f y + g y) x := by
  refine ⟨anaAdd h.ana k.ana,?_⟩
  filter_upwards [h.near,k.near] with y hy hy' u hu
  rw [D_add u hy.ana hy'.ana,hy.perp.self_of_nhds u hu,hy'.perp.self_of_nhds u hu,add_zero]

lemma mul (h : Depends a f x) (k : Depends a g x) : Depends a (fun y => f y * g y) x := by
  refine ⟨anaMul h.ana k.ana,?_⟩
  filter_upwards [h.near,k.near] with y hy hy' u hu
  rw [D_mul u hy.ana hy'.ana,hy.perp.self_of_nhds u hu,hy'.perp.self_of_nhds u hu,
    zero_mul,mul_zero,add_zero]

lemma div (h : Depends a f x) (k : Depends a g x) (hn : g x ≠ 0) :
    Depends a (fun y => f y / g y) x := by
  refine ⟨anaDiv h.ana k.ana hn,?_⟩
  filter_upwards [h.near,k.near,k.ana.continuousAt.eventually_ne hn] with y hy hy' hn' u hu
  rw [D_div u hy.ana hy'.ana hn',hy.perp.self_of_nhds u hu,hy'.perp.self_of_nhds u hu,
    zero_mul,mul_zero,sub_zero,zero_div]

lemma sqrt (h : Depends a f x) (hn : f x ≠ 0) : Depends a (fun y => √(f y)) x := by
  refine ⟨anaSqrt h.ana hn,?_⟩
  filter_upwards [h.near,h.ana.continuousAt.eventually_ne hn] with y hy hn' u hu
  rw [D_sqrt u hy.ana hn',hy.perp.self_of_nhds u hu,zero_div]

lemma grad (h : Depends a f x) (hn : gradient a x ≠ 0) :
    gradient f x = labelSlope a f x • gradient a x :=
  perpendicular_span hn (fun z hz => (D_grad z h.ana).symm.trans (h.perp.self_of_nhds z hz))

lemma grad_near (h : Depends a f x) (ha : AnalyticAt ℝ a x) (hn : gradient a x ≠ 0) :
    gradient f =ᶠ[𝓝 x] fun y => labelSlope a f y • gradient a y := by
  filter_upwards [h.near,(anaGrad ha).continuousAt.eventually_ne hn] with y hy hy'
  exact hy.grad hy'

lemma slope_perp (h : Depends a f x) (ha : AnalyticAt ℝ a x) (hn : gradient a x ≠ 0)
    (hu : gradient a x ⬝ᵥ u = 0) : D u (labelSlope a f) x = 0 := by
  have hd (v : Point) := D_congr v (h.grad_near ha hn)
  have he := D_grad_symm u (gradient a x) h.ana
  have hs := anaLabelSlope ha h.ana hn
  rw [hd u,hd (gradient a x),D_smul u hs (anaGrad ha),D_smul _ hs (anaGrad ha),
    add_dotProduct,add_dotProduct,smul_dotProduct,smul_dotProduct,smul_dotProduct,
    smul_dotProduct,hu,smul_zero,zero_add,D_grad_symm u _ ha,add_eq_right] at he
  exact (smul_eq_zero.mp he).resolve_right (dot_ne hn)

lemma slope (h : Depends a f x) (ha : AnalyticAt ℝ a x) (hn : gradient a x ≠ 0) :
    Depends a (labelSlope a f) x := by
  refine ⟨anaLabelSlope ha h.ana hn,?_⟩
  filter_upwards [h.near,ha.eventually_analyticAt,(anaGrad ha).continuousAt.eventually_ne hn]
    with y hy hy' hn' _ hu
  exact hy.slope_perp hy' hn' hu

end Depends

end Heat.Helmholtz
