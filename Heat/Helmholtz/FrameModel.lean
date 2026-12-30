module

public import Heat.Helmholtz.Normalized
public import Heat.Helmholtz.GaussFrame
public import Heat.Helmholtz.FiberDrift

@[expose] public section

/-! Identify the polynomial model inside the moving frame and eliminate the drift. -/

noncomputable section
namespace Heat.Helmholtz.Fiber
open Flows Real Matrix Set Filter MeasureTheory
open scoped Topology ContDiff


namespace Triad

def model (m : Triad) (P Q K : Scalar) : Model :=
  ⟨along m.V m.s,m.X,m.Y,m.s,m.A,m.B,m.H,K,P,Q,m.p,m.q,
    fun y => m.s y*(m.S y*m.S y)⟩

structure Drift (m : Triad) (P Q K : Scalar) (x : Point) : Prop where
  shape : m.Shape x
  speed : adv m.V m.s x ≠ 0
  bP : Basic m.V x P
  bQ : Basic m.V x Q
  bK : Basic m.V x K
  bH : Basic m.V x m.H
  hp : m.p =ᶠ[𝓝 x] m.s * P + m.H
  hq : m.q =ᶠ[𝓝 x] m.s * Q + K

namespace Drift

variable {m : Triad} {P Q K : Scalar} {x : Point}

lemma near (h : m.Drift P Q K x) : ∀ᶠ y in 𝓝 x, m.Drift P Q K y := by
  filter_upwards [h.shape.near,(anaAdv h.shape.av h.shape.as').continuousAt.eventually_ne h.speed,
    h.bP.near,h.bQ.near,h.bK.near,h.bH.near,
    eventually_eventually_nhds.mpr h.hp,eventually_eventually_nhds.mpr h.hq]
    with y a b c d e f g i
  exact ⟨a,b,c,d,e,f,g,i⟩

lemma deriv {p s P H : Scalar} (E : Field3) (he : p =ᶠ[𝓝 x] s*P+H)
    (hs : AnalyticAt ℝ s x) (hp : AnalyticAt ℝ P x) (hh : AnalyticAt ℝ H x) :
    adv E p x = adv E s x*P x + s x*adv E P x + adv E H x := by
  rw [(adv_congr E he).eq_of_nhds,(adv_add E (hs.mul hp) hh).eq_of_nhds]
  simp only [Pi.add_apply,(adv_mul E hs hp).eq_of_nhds,Pi.mul_apply]

lemma row₁ (h : m.Drift P Q K x) :
    (m.model P Q K).realRow x = 2*m.H x*m.A x-2*K x*m.B x := by
  have hx := h.shape.normal_xx
  have hy := h.shape.normal_yy
  rw [deriv _ h.hp h.shape.as' h.bP.ana h.bH.ana,h.shape.sx] at hx
  rw [deriv _ h.hq h.shape.as' h.bQ.ana h.bK.ana,h.shape.sy] at hy
  simp only [Model.realRow,model,h.hp.eq_of_nhds,h.hq.eq_of_nhds,
    Pi.add_apply,Pi.sub_apply,Pi.mul_apply] at hx hy ⊢
  linear_combination hx - hy

lemma row₂ (h : m.Drift P Q K x) :
    (m.model P Q K).imagRow x = 2*K x*m.A x+2*m.H x*m.B x := by
  have hx := h.shape.normal_xy
  have hy := h.shape.normal_yx
  rw [deriv _ h.hq h.shape.as' h.bQ.ana h.bK.ana,h.shape.sx] at hx
  rw [deriv _ h.hp h.shape.as' h.bP.ana h.bH.ana,h.shape.sy] at hy
  simp only [Model.imagRow,model,h.hp.eq_of_nhds,h.hq.eq_of_nhds,
    Pi.add_apply,Pi.mul_apply] at hx hy ⊢
  linear_combination hx + hy

lemma square (h : m.Shape x) (P Q K : Scalar) :
    let M := m.model P Q K
    4*M.U x*(M.gauss x-M.U x) = 3*M.twist x^2 := by
  simp only [model,Model.gauss,Model.twist,Pi.mul_apply,Pi.sub_apply,h.gauss,h.rotation]
  ring

lemma transport (h : m.Drift P Q K x) :
    let M := m.model P Q K
    3*M.s x*adv M.N M.U x = 3*M.radial x+M.gauss x-M.U x := by
  have he := h.shape
  have hr : m.p x*m.A x - m.q x*m.B x - m.p x*m.p x - adv m.X m.p x =
      m.s x*(adv m.V m.S x + m.S x^2 - m.J x^2) := by
    linear_combination -he.normal_xx
  simp only [model,Model.radial,Model.gauss,Pi.mul_apply,Pi.sub_apply,hr,he.gauss,adv_along]
  rw [product _ he.as' (anaMul he.aS he.aS),product _ he.aS he.aS]
  have hn := h.speed
  field_simp
  rw [he.sv]
  ring

lemma valid (h : m.Drift P Q K x) : (m.model P Q K).Valid x := by
  have a := h.shape
  exact ⟨normalize a.av a.ax a.as' h.speed (a.vx.mono fun y hy => ⟨m.p y,hy⟩),
    normalize a.av a.ay a.as' h.speed (a.vy.mono fun y hy => ⟨m.q y,hy⟩),
    h.bH.rescale _,h.bK.rescale _,h.bP.rescale _,h.bQ.rescale _,
    a.aA,a.aB,anaMul a.as' (anaMul a.aS a.aS),h.hp,h.hq,
    a.near.mono fun _ hy => hy.sx.trans (mul_assoc _ _ _),
    a.near.mono fun _ hy => hy.sy.trans (mul_assoc _ _ _),
    h.near.mono fun _ hy => hy.row₁,h.near.mono fun _ hy => hy.row₂,
    a.near.mono fun _ hy => square hy P Q K,h.near.mono fun _ hy => hy.transport⟩

theorem zero (h : m.Drift P Q K x) : P x = 0 ∧ Q x = 0 := h.valid.drift_zero

end Drift

end Triad

end Heat.Helmholtz.Fiber
