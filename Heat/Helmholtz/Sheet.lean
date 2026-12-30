module

public import Heat.Helmholtz.Dependent

@[expose] public section

/-! Regular isoparametric germs and their unit normal fields. -/

noncomputable section
namespace Heat.Helmholtz
open Flows Real Matrix Set Filter MeasureTheory
open scoped Topology ContDiff

variable {a f : Scalar} {x u v : Point} {A : Point → Point}

def normalize (v : Point) := (√(v ⬝ᵥ v))⁻¹ • v

lemma unit_normalize (hv : v ≠ 0) : normalize v ⬝ᵥ normalize v = 1 := by
  have hp := dot_pos hv
  rw [normalize,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    ← mul_assoc,← mul_inv,← sq,sq_sqrt hp.le,inv_mul_cancel₀ hp.ne']

lemma anaNormalize (ha : AnalyticAt ℝ A x) (hn : A x ≠ 0) :
    AnalyticAt ℝ (fun y => normalize (A y)) x :=
  anaSmul (anaInv (anaSqrt (anaDot ha ha) (dot_ne hn)) (sqrt_pos.mpr (dot_pos hn)).ne') ha

def speed (a : Scalar) (x : Point) := √(speedSq a x)

def normalField (a : Scalar) (x : Point) := normalize (gradient a x)

def mean (a : Scalar) := divergence (normalField a)

def spanSq (a : Scalar) (x : Point) :=
  D (D (axis 0) (normalField a) x) (normalField a) x 0 +
  D (D (axis 1) (normalField a) x) (normalField a) x 1 +
  D (D (axis 2) (normalField a) x) (normalField a) x 2

structure Sheet (a : Scalar) (x : Point) : Prop where
  ana : AnalyticAt ℝ a x
  regular : gradient a x ≠ 0
  metric : Depends a (speedSq a) x
  drift : Depends a (laplacian a) x

lemma sheet_of_eigen {B : Set Point} {μ : ℝ} (ha : EigenOn B a μ)
    (ho : IsOpen B) (hx : x ∈ B) (hr : gradient a x ≠ 0) (hd : Depends a (speedSq a) x) :
    Sheet a x := by
  have h := Reg.eigen_analytic ho ha x hx
  exact ⟨h,hr,hd,((Depends.const _ μ _).mul (Depends.self h)).cong
    (show laplacian a =ᶠ[𝓝 x] fun y => μ * a y from (ho.eventually_mem hx).mono ha.2).symm⟩

namespace Sheet
variable (h : Sheet a x)
include h

lemma near : ∀ᶠ y in 𝓝 x, Sheet a y := by
  filter_upwards [h.ana.eventually_analyticAt,(anaGrad h.ana).continuousAt.eventually_ne h.regular,
    h.metric.near,h.drift.near] with y ha hr hd hf
  exact ⟨ha,hr,hd,hf⟩

lemma speed_pos : 0 < speed a x := sqrt_pos.mpr (dot_pos h.regular)

lemma speed_basic : Depends a (speed a) x := h.metric.sqrt (dot_ne h.regular)

lemma inv_speed : Depends a (fun y => (speed a y)⁻¹) x := by
  simpa only [one_div] using (Depends.const a 1 x).div h.speed_basic h.speed_pos.ne'

lemma unit : normalField a x ⬝ᵥ normalField a x = 1 := unit_normalize h.regular

lemma anaN : AnalyticAt ℝ (normalField a) x := anaNormalize (anaGrad h.ana) h.regular

lemma grad : gradient a x = speed a x • normalField a x :=
  (smul_inv_smul₀ h.speed_pos.ne' (gradient a x)).symm

lemma DN_perp (u : Point) : D u (normalField a) x ⬝ᵥ normalField a x = 0 := by
  have he : (fun y => normalField a y ⬝ᵥ normalField a y) =ᶠ[𝓝 x] fun _ => 1 :=
    h.near.mono fun _ hy => hy.unit
  have hd := D_congr u he
  rw [D_dot u h.anaN h.anaN,D_const,dotProduct_comm (normalField a x)] at hd
  exact add_self_eq_zero.mp hd

lemma DN_symm (u v : Point) :
    D u (normalField a) x ⬝ᵥ v = D v (normalField a) x ⬝ᵥ u := by
  let g := fun y => (speed a y)⁻¹
  have hg : Depends a g x := h.inv_speed
  have he (u : Point) : D u (normalField a) x = D u g x • gradient a x +
      g x • D u (gradient a) x := D_smul u hg.ana (anaGrad h.ana)
  simp only [he,add_dotProduct,smul_dotProduct,smul_eq_mul,D_grad _ hg.ana,hg.grad h.regular]
  rw [D_grad_symm u v h.ana]
  ring

lemma geodesic : D (normalField a x) (normalField a) x = 0 := by
  apply dotProduct_eq
  intro u
  rw [h.DN_symm, h.DN_perp, zero_dotProduct]

lemma eval (hf : Depends a f x) (u : Point) :
    D u f x = D (normalField a x) f x * (normalField a x ⬝ᵥ u) := by
  rw [D_grad _ hf.ana,D_grad _ hf.ana,hf.grad h.regular,h.grad]
  simp only [smul_dotProduct,smul_eq_mul,h.unit]
  ring

lemma mean_basic : Depends a (mean a) x := by
  let g := fun y => (speed a y)⁻¹
  have hg : Depends a g x := h.inv_speed
  apply (((hg.slope h.ana h.regular).mul h.metric).add (hg.mul h.drift)).cong
  filter_upwards [h.near,hg.near] with y hy hg'
  have he := divergence_smul hg'.ana (anaGrad hy.ana)
  rw [hg'.grad hy.regular,smul_dotProduct,smul_eq_mul,divergence_grad hy.ana] at he
  exact he.symm

lemma normal_basic (hf : Depends a f x) : Depends a (adv (normalField a) f) x := by
  apply ((hf.slope h.ana h.regular).mul h.speed_basic).cong
  filter_upwards [h.near,hf.near] with y hy hf'
  change _ = D (normalField a y) f y
  rw [D_grad _ hf'.ana,hf'.grad hy.regular,hy.grad,
    smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul,hy.unit,mul_one]

lemma Riccati (u : Point) : D (normalField a x) (D u (normalField a)) x =
    -D (D u (normalField a) x) (normalField a) x := by
  have he : adv (normalField a) (normalField a) =ᶠ[𝓝 x] fun _ => 0 :=
    h.near.mono fun _ hy => hy.geodesic
  have hh := D_congr u he
  rw [D_adv_comm _ h.anaN h.anaN,D_const,add_comm] at hh
  exact eq_neg_of_add_eq_zero_left hh

lemma mean_deriv : D (normalField a x) (mean a) x = -spanSq a x := by
  rw [mean,D_divergence _ h.anaN,h.Riccati,h.Riccati,h.Riccati,spanSq]
  simp only [Pi.neg_apply]
  ring

lemma span_basic : Depends a (spanSq a) x := by
  apply ((Depends.const a 0 x).sub (h.normal_basic h.mean_basic)).cong
  filter_upwards [h.near] with y hy
  change 0 - D (normalField a y) (mean a) y = spanSq a y
  rw [hy.mean_deriv,sub_neg_eq_add,zero_add]

end Sheet

end Heat.Helmholtz
