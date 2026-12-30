module

public import Heat.Helmholtz.NormalCurvature

@[expose] public section

/-! The horizontal sectional curvature and the commutator
on the vertical coordinate. -/

noncomputable section
namespace Heat.Helmholtz.Fiber
open Flows Real Matrix Set Filter MeasureTheory
open scoped Topology ContDiff


namespace Triad.Shape

variable {m : Triad} {x : Point}

lemma gauss (h : m.Shape x) :
    adv m.X m.H x - adv m.X m.A x - adv m.Y m.B x - m.H x*(m.H x-m.A x) =
    m.s x*(m.S x^2 + 3*m.J x^2) := by
  have he := flat (r:=fun y => m.s y*(m.H y-m.A y)) (t:=fun y => m.s y*m.B y)
    h.ax h.ay h.ay h.ax h.pyyx h.pxyx
  have hd : adv m.X (fun y => m.H y - m.A y) x =
      adv m.X m.H x - adv m.X m.A x := D_sub _ h.aH h.aA
  rw [product _ h.as' (anaSub h.aH h.aA),hd,product _ h.as' h.aB,h.sx,h.sy,
    h.xy.self_of_nhds,D_vec_add,D_field,D_field,add_dotProduct,smul_dotProduct,
    smul_dotProduct,h.pyyx.self_of_nhds,h.pvyx.self_of_nhds,smul_eq_mul,smul_eq_mul,
    h.cyy,h.cxx,h.frame.dot,h.cxy,h.cyx,h.frame.dot] at he
  apply mul_left_cancel₀ h.frame.ne
  linear_combination he

lemma rotation (h : m.Shape x) :
    adv m.X m.B x - adv m.Y m.A x - m.H x*m.B x = 2*m.s x*m.S x*m.J x := by
  have he := adv_comm h.ax h.ay h.as'
  have hx : adv m.X m.s =ᶠ[𝓝 x] fun y => 2*(m.s y*m.A y) := by
    filter_upwards [h.near] with y hy
    rw [hy.sx,mul_assoc]
  have hy : adv m.Y m.s =ᶠ[𝓝 x] fun y => 2*(m.s y*m.B y) := by
    filter_upwards [h.near] with y hy'
    rw [hy'.sy,mul_assoc]
  rw [(adv_congr m.X hy).eq_of_nhds,(adv_congr m.Y hx).eq_of_nhds,
    product _ analyticAt_const (anaMul h.as' h.aB),product _ analyticAt_const (anaMul h.as' h.aA),
    product _ h.as' h.aB,product _ h.as' h.aA,h.sx,h.sy,
    h.xy.self_of_nhds,D_vec_add,D_vec_smul,D_vec_smul,smul_eq_mul,smul_eq_mul] at he
  have h₁ : D (m.Y x) m.s x = 2*m.s x*m.B x := h.sy
  have h₂ : D (m.V x) m.s x = 2*m.s x*m.S x := h.sv
  rw [h₁,h₂] at he
  simp only [adv,D_const] at he
  apply mul_left_cancel₀ h.frame.ne
  unfold adv
  linear_combination he/2

end Triad.Shape

end Heat.Helmholtz.Fiber
