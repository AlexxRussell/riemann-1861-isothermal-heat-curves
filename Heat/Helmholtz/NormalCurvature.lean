module

public import Heat.Helmholtz.FrameFlat

@[expose] public section

/-! Four normal curvature identities in the scaled frame. -/

noncomputable section
namespace Heat.Helmholtz.Fiber
open Flows Real Matrix Set Filter MeasureTheory
open scoped Topology ContDiff


lemma D_field (c : ℝ) (X F : Field3) (x : Point) :
    D (c • X x) F x = c • adv X F x := D_vec_smul _ _ _ _

lemma product (X : Field3) {f g : Scalar} {x : Point} (hf : AnalyticAt ℝ f x)
    (hg : AnalyticAt ℝ g x) :
    adv X (fun z => f z * g z) x = adv X f x * g x + f x * adv X g x :=
  D_mul _ hf hg

namespace Triad.Shape

variable {m : Triad} {x : Point}

lemma vertical_dot (h : m.Shape x) (a b c : ℝ) :
    adv m.V m.V x ⬝ᵥ blend (m.X x) (m.Y x) (m.V x) a b c =
      -m.p x*a-m.q x*b := by
  rw [h.cvv,h.frame.dot]
  field_simp [h.frame.ne]
  ring

lemma normal_xx (h : m.Shape x) :
    m.s x*(adv m.V m.S x + m.S x^2 - m.J x^2) =
    -adv m.X m.p x + m.p x*m.A x - m.q x*m.B x - m.p x^2 := by
  have he := flat (r:=fun y => -m.p y) (t:=fun y => m.s y*m.S y)
    h.ax h.av h.av h.ax h.pvvx h.pxvx
  rw [adv_neg _ _ _ h.ap,product _ h.as' h.aS,h.sv,h.bxv,← neg_smul,D_field,
    smul_dotProduct,h.pvvx.self_of_nhds,smul_eq_mul,h.cxx,h.vertical_dot,
    h.cxv,h.cvx,h.frame.dot] at he
  linear_combination -he

lemma normal_yy (h : m.Shape x) :
    m.s x*(adv m.V m.S x + m.S x^2 - m.J x^2) =
    -adv m.Y m.q x - m.p x*(m.A x-m.H x) + m.q x*m.B x - m.q x^2 := by
  have he := flat (r:=fun y => -m.q y) (t:=fun y => m.s y*m.S y)
    h.ay h.av h.av h.ay h.pvvy h.pyvy
  rw [adv_neg _ _ _ h.aq,product _ h.as' h.aS,h.sv,h.byv,← neg_smul,D_field,
    smul_dotProduct,h.pvvy.self_of_nhds,smul_eq_mul,h.cyy,h.vertical_dot,
    h.cyv,h.cvy,h.frame.dot] at he
  linear_combination -he

lemma normal_xy (h : m.Shape x) :
    m.s x*(-adv m.V m.J x - 2*m.S x*m.J x) =
    -adv m.X m.q x + m.q x*m.A x + m.p x*m.B x - m.p x*m.q x := by
  have he := flat (r:=fun y => -m.q y) (t:=fun y => -(m.s y*m.J y))
    h.ax h.av h.av h.ay h.pvvy h.pxvy
  rw [adv_neg _ _ _ h.aq,adv_neg _ _ _ (anaMul h.as' h.aJ),product _ h.as' h.aJ,h.sv,
    h.bxv,← neg_smul,D_field,smul_dotProduct,h.pvvy.self_of_nhds,smul_eq_mul,
    h.cxy,h.vertical_dot,h.cxv,h.cvy,h.frame.dot] at he
  linear_combination -he

lemma normal_yx (h : m.Shape x) :
    m.s x*(adv m.V m.J x + 2*m.S x*m.J x) =
    -adv m.Y m.p x + m.p x*m.B x + m.q x*(m.A x-m.H x) - m.p x*m.q x := by
  have he := flat (r:=fun y => -m.p y) (t:=fun y => m.s y*m.J y)
    h.ay h.av h.av h.ax h.pvvx h.pyvx
  rw [adv_neg _ _ _ h.ap,product _ h.as' h.aJ,h.sv,h.byv,← neg_smul,D_field,
    smul_dotProduct,h.pvvx.self_of_nhds,smul_eq_mul,h.cyx,h.vertical_dot,
    h.cyv,h.cvx,h.frame.dot] at he
  linear_combination -he

end Triad.Shape

end Heat.Helmholtz.Fiber
