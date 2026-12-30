module

public import Heat.Helmholtz.FrameDerivatives

@[expose] public section

/-! Flat curvature in scalar projections. The derivatives of the
moving frame in the last slot contribute the two inner products. -/

noncomputable section
namespace Heat.Helmholtz.Fiber
open Flows Real Matrix Set Filter MeasureTheory
open scoped Topology ContDiff


variable {X Y W Z : Field3} {r t : Scalar} {x : Point}

lemma flat (hx : AnalyticAt ℝ X x) (hy : AnalyticAt ℝ Y x)
    (hw : AnalyticAt ℝ W x) (hz : AnalyticAt ℝ Z x)
    (hr : ∀ᶠ y in 𝓝 x, adv Y W y ⬝ᵥ Z y = r y)
    (ht : ∀ᶠ y in 𝓝 x, adv X W y ⬝ᵥ Z y = t y) :
    adv X r x - adv Y t x = (D (bracket X Y x) W x ⬝ᵥ Z x) +
      (adv Y W x ⬝ᵥ adv X Z x) - (adv X W x ⬝ᵥ adv Y Z x) := by
  have hr' : (fun y => adv Y W y ⬝ᵥ Z y) =ᶠ[𝓝 x] r := hr
  have ht' : (fun y => adv X W y ⬝ᵥ Z y) =ᶠ[𝓝 x] t := ht
  rw [← adv_comm hx hy hw,sub_dotProduct]
  change D (X x) r x - D (Y x) t x = _
  rw [← D_congr _ hr',← D_congr _ ht',D_dot _ (anaAdv hy hw) hz,D_dot _ (anaAdv hx hw) hz]
  unfold adv
  ring

lemma adv_neg (X : Field3) (f : Scalar) (x : Point) (hf : AnalyticAt ℝ f x) :
    adv X (fun z => - f z) x = -adv X f x := by
  simpa only [Pi.sub_apply,zero_sub,adv,D_const] using
    D_sub (X x) (f:=fun _ => (0:ℝ)) analyticAt_const hf

namespace Scaled

variable {P Q T : Point} {s : ℝ} (h : Scaled P Q T s)
include h

lemma dotX (a b c : ℝ) :
    blend P Q T a b c ⬝ᵥ P = s*a := by
  simp only [blend,add_dotProduct,smul_dotProduct,h.xx,h.yx,h.vx,smul_eq_mul]
  ring

lemma dotY (a b c : ℝ) :
    blend P Q T a b c ⬝ᵥ Q = s*b := by
  simp only [blend,add_dotProduct,smul_dotProduct,h.xy,h.yy,h.vy,smul_eq_mul]
  ring

end Scaled

namespace Triad.Shape

variable {m : Triad}

lemma pvvx (h : m.Shape x) :
    ∀ᶠ y in 𝓝 x, adv m.V m.V y ⬝ᵥ m.X y = -m.p y := by
  filter_upwards [h.near] with y hy
  rw [hy.cvv,hy.frame.dotX]
  field_simp [hy.frame.ne]

lemma pvvy (h : m.Shape x) :
    ∀ᶠ y in 𝓝 x, adv m.V m.V y ⬝ᵥ m.Y y = -m.q y := by
  filter_upwards [h.near] with y hy
  rw [hy.cvv,hy.frame.dotY]
  field_simp [hy.frame.ne]

lemma pxvx (h : m.Shape x) :
    ∀ᶠ y in 𝓝 x, adv m.X m.V y ⬝ᵥ m.X y = m.s y*m.S y := by
  filter_upwards [h.near] with y hy
  rw [hy.cxv,hy.frame.dotX]

lemma pxvy (h : m.Shape x) :
    ∀ᶠ y in 𝓝 x, adv m.X m.V y ⬝ᵥ m.Y y = -(m.s y*m.J y) := by
  filter_upwards [h.near] with y hy
  rw [hy.cxv,hy.frame.dotY]
  ring

lemma pyvx (h : m.Shape x) :
    ∀ᶠ y in 𝓝 x, adv m.Y m.V y ⬝ᵥ m.X y = m.s y*m.J y := by
  filter_upwards [h.near] with y hy
  rw [hy.cyv,hy.frame.dotX]

lemma pyvy (h : m.Shape x) :
    ∀ᶠ y in 𝓝 x, adv m.Y m.V y ⬝ᵥ m.Y y = m.s y*m.S y := by
  filter_upwards [h.near] with y hy
  rw [hy.cyv,hy.frame.dotY]

lemma pyyx (h : m.Shape x) :
    ∀ᶠ y in 𝓝 x, adv m.Y m.Y y ⬝ᵥ m.X y = m.s y*(m.H y-m.A y) := by
  filter_upwards [h.near] with y hy
  rw [hy.cyy,hy.frame.dotX]

lemma pxyx (h : m.Shape x) :
    ∀ᶠ y in 𝓝 x, adv m.X m.Y y ⬝ᵥ m.X y = m.s y*m.B y := by
  filter_upwards [h.near] with y hy
  rw [hy.cxy,hy.frame.dotX]

lemma pvyx (h : m.Shape x) :
    ∀ᶠ y in 𝓝 x, adv m.V m.Y y ⬝ᵥ m.X y = m.s y*m.J y := by
  filter_upwards [h.near] with y hy
  rw [hy.cvy,hy.frame.dotX]

end Triad.Shape

end Heat.Helmholtz.Fiber
