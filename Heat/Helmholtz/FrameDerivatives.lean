module

public import Heat.Helmholtz.MetricTable

@[expose] public section

/-! The Euclidean connection in the adapted frame. -/

noncomputable section
namespace Heat.Helmholtz.Fiber
open Flows Real Matrix Set Filter MeasureTheory
open scoped Topology ContDiff

namespace Triad.Shape

variable {m : Triad} {x : Point}

lemma cxx (h : m.Shape x) :
    adv m.X m.X x = blend (m.X x) (m.Y x) (m.V x)
      (m.A x) (-m.B x) (-m.s x*m.S x) := by
  apply h.identify h.ax h.ax
  all_goals simp only [twice,same_bracket,zero_dotProduct,h.dxx,h.sx,h.xy.self_of_nhds,
    add_dotProduct,h.frame.yx,h.frame.vx,smul_dotProduct,smul_eq_mul,h.byx,neg_dotProduct,h.dxy,
    h.sy,h.bxv,h.vx.self_of_nhds,h.dxv,h.sv]
  all_goals ring

lemma cxy (h : m.Shape x) :
    adv m.X m.Y x = blend (m.X x) (m.Y x) (m.V x)
      (m.B x) (m.A x) (m.s x*m.J x) := by
  apply h.identify h.ax h.ay
  all_goals simp only [twice,h.xy.self_of_nhds,add_dotProduct,h.frame.yx,h.frame.vx,
    smul_dotProduct,smul_eq_mul,h.byx,neg_dotProduct,same_bracket,zero_dotProduct,h.dyx,h.dxx,
    h.sy,h.dxy,h.frame.yy,h.frame.vy,h.dyy,h.sx,h.frame.yv,h.frame.vv,h.byv,h.vx.self_of_nhds,
    h.dyv,h.dxv]
  all_goals ring

lemma cxv (h : m.Shape x) :
    adv m.X m.V x = blend (m.X x) (m.Y x) (m.V x)
      (m.S x) (-m.J x) 0 := by
  apply h.identify h.ax h.av
  all_goals simp only [twice,h.bxv,neg_dotProduct,h.frame.vx,smul_dotProduct,smul_eq_mul,
    h.vx.self_of_nhds,same_bracket,zero_dotProduct,h.dvx,h.dxx,h.sv,h.dxv,h.frame.vy,
    h.vy.self_of_nhds,h.byx,add_dotProduct,h.frame.yv,h.frame.vv,h.dvy,h.dxy,h.dvv]
  all_goals ring

lemma cyx (h : m.Shape x) :
    adv m.Y m.X x = blend (m.X x) (m.Y x) (m.V x)
      (m.B x) (m.A x-m.H x) (-m.s x*m.J x) := by
  apply h.identify h.ay h.ax
  all_goals simp only [twice,h.byx,neg_dotProduct,add_dotProduct,h.frame.yx,h.frame.vx,
    smul_dotProduct,smul_eq_mul,same_bracket,zero_dotProduct,h.xy.self_of_nhds,h.dxx,h.sy,h.dyx,
    h.frame.yy,h.frame.vy,h.dxy,h.dyy,h.sx,h.frame.yv,h.frame.vv,h.bxv,h.vy.self_of_nhds,h.dxv,
    h.dyv]
  all_goals ring

lemma cyy (h : m.Shape x) :
    adv m.Y m.Y x = blend (m.X x) (m.Y x) (m.V x)
      (m.H x-m.A x) (m.B x) (-m.s x*m.S x) := by
  apply h.identify h.ay h.ay
  all_goals simp only [twice,same_bracket,zero_dotProduct,h.byx,neg_dotProduct,add_dotProduct,
    h.frame.yy,h.frame.vy,smul_dotProduct,smul_eq_mul,h.xy.self_of_nhds,h.dyx,h.dyy,h.sx,h.sy,
    h.byv,h.vy.self_of_nhds,h.dyv,h.sv]
  all_goals ring

lemma cyv (h : m.Shape x) :
    adv m.Y m.V x = blend (m.X x) (m.Y x) (m.V x)
      (m.J x) (m.S x) 0 := by
  apply h.identify h.ay h.av
  all_goals simp only [twice,h.byv,neg_dotProduct,h.frame.vx,smul_dotProduct,smul_eq_mul,
    h.vx.self_of_nhds,h.frame.vy,h.xy.self_of_nhds,add_dotProduct,h.frame.yv,h.frame.vv,h.dvx,
    h.dyx,h.dyv,h.vy.self_of_nhds,same_bracket,zero_dotProduct,h.dvy,h.dyy,h.sv,h.dvv]
  all_goals ring

lemma cvx (h : m.Shape x) :
    adv m.V m.X x = blend (m.X x) (m.Y x) (m.V x)
      (m.S x) (-m.J x) (m.p x) := by
  apply h.identify h.av h.ax
  all_goals simp only [twice,h.vx.self_of_nhds,h.frame.vx,smul_dotProduct,smul_eq_mul,
    same_bracket,zero_dotProduct,h.bxv,neg_dotProduct,h.dxx,h.sv,h.dvx,h.frame.vy,
    h.xy.self_of_nhds,add_dotProduct,h.frame.yv,h.frame.vv,h.byv,h.dxy,h.dvy,h.dxv,h.dvv]
  all_goals ring

lemma cvy (h : m.Shape x) :
    adv m.V m.Y x = blend (m.X x) (m.Y x) (m.V x)
      (m.J x) (m.S x) (m.q x) := by
  apply h.identify h.av h.ay
  all_goals simp only [twice,h.vy.self_of_nhds,h.frame.vx,smul_dotProduct,smul_eq_mul,h.byx,
    neg_dotProduct,add_dotProduct,h.frame.yv,h.frame.vv,h.bxv,h.frame.vy,h.dyx,h.dvx,h.dvy,
    same_bracket,zero_dotProduct,h.byv,h.dyy,h.sv,h.dyv,h.dvv]
  all_goals ring

lemma cvv (h : m.Shape x) :
    adv m.V m.V x = blend (m.X x) (m.Y x) (m.V x)
      (-m.p x/m.s x) (-m.q x/m.s x) 0 := by
  apply h.identify h.av h.av
  all_goals simp only [twice,same_bracket,zero_dotProduct,h.vx.self_of_nhds,h.frame.vv,
    smul_dotProduct,smul_eq_mul,h.bxv,neg_dotProduct,h.dvx,h.dvv,h.vy.self_of_nhds,h.byv,h.dvy]
  all_goals field_simp [h.frame.ne]
  all_goals ring

end Triad.Shape

end Heat.Helmholtz.Fiber
