module

public import Heat.Helmholtz.FrameModel

@[expose] public section

/-! Differentiating a basic scalar in a horizontally projectable direction
preserves basicness. Its Euclidean Laplacian is a horizontal second-order
operator with a first-order term coming from the frame. -/

noncomputable section
namespace Heat.Helmholtz.Fiber
open Flows Real Matrix Set Filter MeasureTheory
open scoped Topology ContDiff


variable {V W : Field3} {m : Triad} {x : Point} {f : Scalar}

lemma Basic.horizontal (h : Basic V x f) (hv : AnalyticAt ℝ V x)
    (hw : AnalyticAt ℝ W x) (hc : ∀ᶠ y in 𝓝 x, ∃ c : ℝ, bracket V W y = c • V y) :
    Basic V x (adv W f) := by
  refine ⟨anaAdv hw h.ana,?_⟩
  filter_upwards [h.near,hv.eventually_analyticAt,hw.eventually_analyticAt,hc,
    adv_congr W h.flat] with y hy hyv hyw hyc hyd
  obtain ⟨c,hc⟩ := hyc
  have he := adv_comm hyv hyw hy.ana
  rw [hc,D_vec_smul,show D (V y) f y = 0 from hy.zero,smul_zero,hyd,show adv W (0 : Scalar) y = 0 from D_const _ _ _,
    sub_zero] at he
  exact he

lemma direction (W : Field3) (hf : AnalyticAt ℝ f x) :
    gradient f x ⬝ᵥ W x = adv W f x := (D_grad _ hf).symm

lemma second_direction (hw : AnalyticAt ℝ W x) (hf : AnalyticAt ℝ f x) :
    adv W (adv W f) x = adv W (gradient f) x ⬝ᵥ W x + gradient f x ⬝ᵥ adv W W x := by
  have he : adv W f =ᶠ[𝓝 x] fun y => gradient f y ⬝ᵥ W y :=
    hf.eventually_analyticAt.mono fun _ h => (direction W h).symm
  rw [(adv_congr W he).eq_of_nhds]
  exact D_dot _ (anaGrad hf) hw

namespace Triad.Shape

lemma x_basic (h : m.Shape x) (hf : Basic m.V x f) : Basic m.V x (adv m.X f) :=
  hf.horizontal h.av h.ax (h.vx.mono fun y hy => ⟨m.p y,hy⟩)

lemma y_basic (h : m.Shape x) (hf : Basic m.V x f) : Basic m.V x (adv m.Y f) :=
  hf.horizontal h.av h.ay (h.vy.mono fun y hy => ⟨m.q y,hy⟩)

lemma lap (h : m.Shape x) (hf : Basic m.V x f) :
    m.s x * laplacian f x = adv m.X (adv m.X f) x + adv m.Y (adv m.Y f) x -
      m.H x * adv m.X f x + m.p x * adv m.X f x + m.q x * adv m.Y f x := by
  have ht : m.s x * laplacian f x =
      adv m.X (gradient f) x ⬝ᵥ m.X x + adv m.Y (gradient f) x ⬝ᵥ m.Y x +
      m.s x * (adv m.V (gradient f) x ⬝ᵥ m.V x) := by
    rw [lap_trace hf.ana]
    exact h.frame.trace (fderiv ℝ (gradient f) x).toLinearMap
  have hv : adv m.V (adv m.V f) x = 0 :=
    (adv_congr m.V hf.flat).eq_of_nhds.trans (D_const _ _ _)
  rw [second_direction h.av hf.ana,h.cvv] at hv
  rw [ht,second_direction h.ax hf.ana,second_direction h.ay hf.ana,h.cxx,h.cyy]
  simp only [blend,dotProduct_add,dotProduct_smul,smul_eq_mul,
    direction m.X hf.ana,direction m.Y hf.ana,direction m.V hf.ana,hf.zero] at hv ⊢
  have hn := h.frame.ne
  field_simp at hv
  linear_combination hv

end Triad.Shape

end Heat.Helmholtz.Fiber
