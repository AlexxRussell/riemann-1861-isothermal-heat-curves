module

public import Heat.Helmholtz.Triad

@[expose] public section

/-! Metric derivatives and commutators in the three distinguished directions. -/

noncomputable section
namespace Heat.Helmholtz.Fiber
open Flows Real Matrix Set Filter MeasureTheory
open scoped Topology ContDiff


def twice (E F G : Field3) (x : Point) :=
  adv E (metric F G) x + adv F (metric E G) x - adv G (metric E F) x +
  (bracket E F x ⬝ᵥ G x) - (bracket F G x ⬝ᵥ E x) + (bracket G E x ⬝ᵥ F x)

lemma same_bracket (E : Field3) (x : Point) : bracket E E x = 0 := sub_self _

lemma reverse_bracket (E F : Field3) (x : Point) : bracket E F x = -bracket F E x :=
  (neg_sub (adv F E x) (adv E F x)).symm

namespace Triad.Shape

variable {m : Triad} {x : Point}

lemma identify (h : m.Shape x) {E F : Field3} (he : AnalyticAt ℝ E x)
    (hf : AnalyticAt ℝ F x) {a b c : ℝ}
    (ex : twice E F m.X x = 2*(m.s x*a)) (ey : twice E F m.Y x = 2*(m.s x*b))
    (ev : twice E F m.V x = 2*c) :
    adv E F x = blend (m.X x) (m.Y x) (m.V x) a b c :=
  h.frame.identify (mul_left_cancel₀ two_ne_zero ((koszul he hf h.ax).trans ex))
    (mul_left_cancel₀ two_ne_zero ((koszul he hf h.ay).trans ey))
    (mul_left_cancel₀ two_ne_zero ((koszul he hf h.av).trans ev))

lemma dxx (h : m.Shape x) (W : Field3) :
    adv W (metric m.X m.X) x = adv W m.s x := by
  have he : metric m.X m.X =ᶠ[𝓝 x] m.s :=
    h.basis.mono fun _ hh => hh.xx
  exact (adv_congr W he).eq_of_nhds

lemma dyy (h : m.Shape x) (W : Field3) :
    adv W (metric m.Y m.Y) x = adv W m.s x := by
  have he : metric m.Y m.Y =ᶠ[𝓝 x] m.s :=
    h.basis.mono fun _ hh => hh.yy
  exact (adv_congr W he).eq_of_nhds

lemma dvv (h : m.Shape x) (W : Field3) :
    adv W (metric m.V m.V) x = 0 := by
  have he : metric m.V m.V =ᶠ[𝓝 x] (fun _ => 1) :=
    h.basis.mono fun _ hh => hh.vv
  exact (adv_congr W he).eq_of_nhds.trans (D_const _ _ _)

lemma dxy (h : m.Shape x) (W : Field3) :
    adv W (metric m.X m.Y) x = 0 := by
  have he : metric m.X m.Y =ᶠ[𝓝 x] (fun _ => 0) :=
    h.basis.mono fun _ hh => hh.xy
  exact (adv_congr W he).eq_of_nhds.trans (D_const _ _ _)

lemma dyx (h : m.Shape x) (W : Field3) :
    adv W (metric m.Y m.X) x = 0 := by
  have he : metric m.Y m.X =ᶠ[𝓝 x] (fun _ => 0) :=
    h.basis.mono fun _ hh => hh.yx
  exact (adv_congr W he).eq_of_nhds.trans (D_const _ _ _)

lemma dxv (h : m.Shape x) (W : Field3) :
    adv W (metric m.X m.V) x = 0 := by
  have he : metric m.X m.V =ᶠ[𝓝 x] (fun _ => 0) :=
    h.basis.mono fun _ hh => hh.xv
  exact (adv_congr W he).eq_of_nhds.trans (D_const _ _ _)

lemma dvx (h : m.Shape x) (W : Field3) :
    adv W (metric m.V m.X) x = 0 := by
  have he : metric m.V m.X =ᶠ[𝓝 x] (fun _ => 0) :=
    h.basis.mono fun _ hh => hh.vx
  exact (adv_congr W he).eq_of_nhds.trans (D_const _ _ _)

lemma dyv (h : m.Shape x) (W : Field3) :
    adv W (metric m.Y m.V) x = 0 := by
  have he : metric m.Y m.V =ᶠ[𝓝 x] (fun _ => 0) :=
    h.basis.mono fun _ hh => hh.yv
  exact (adv_congr W he).eq_of_nhds.trans (D_const _ _ _)

lemma dvy (h : m.Shape x) (W : Field3) :
    adv W (metric m.V m.Y) x = 0 := by
  have he : metric m.V m.Y =ᶠ[𝓝 x] (fun _ => 0) :=
    h.basis.mono fun _ hh => hh.vy
  exact (adv_congr W he).eq_of_nhds.trans (D_const _ _ _)

lemma bxv (h : m.Shape x) : bracket m.X m.V x = -(m.p x • m.V x) := by
  rw [reverse_bracket,h.vx.self_of_nhds]

lemma byv (h : m.Shape x) : bracket m.Y m.V x = -(m.q x • m.V x) := by
  rw [reverse_bracket,h.vy.self_of_nhds]

lemma byx (h : m.Shape x) : bracket m.Y m.X x =
    -(m.H x • m.Y x + (2*m.s x*m.J x) • m.V x) := by
  rw [reverse_bracket,h.xy.self_of_nhds]

end Triad.Shape

end Heat.Helmholtz.Fiber
