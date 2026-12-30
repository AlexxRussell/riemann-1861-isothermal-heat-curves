module

public import Heat.Helmholtz.VerticalElimination

@[expose] public section

/-! An abstract system of scalar identities obtained from an orthogonal
frame. The drift coefficients P and Q must vanish in every such system. -/

noncomputable section
namespace Heat.Helmholtz.Fiber
open Flows Real Matrix Set Filter MeasureTheory
open scoped Topology ContDiff


structure Model where
  N : Field3
  X : Field3
  Y : Field3
  s : Scalar
  A : Scalar
  B : Scalar
  H : Scalar
  K : Scalar
  P : Scalar
  Q : Scalar
  p : Scalar
  q : Scalar
  U : Scalar

namespace Model

variable (m : Model)

def realRow := m.s*(adv m.X m.P - adv m.Y m.Q) + adv m.X m.H - adv m.Y m.K +
  m.p*m.H + m.p*m.p - m.q*m.q

def imagRow := m.s*(adv m.X m.Q + adv m.Y m.P) + adv m.X m.K + adv m.Y m.H +
  m.q*m.H + (fun _ => (2:ℝ))*(m.p*m.q)

def gauss := adv m.X m.H - adv m.X m.A - adv m.Y m.B - m.H*(m.H-m.A)

def twist := adv m.X m.B - adv m.Y m.A - m.H*m.B

def radial := m.p*m.A - m.q*m.B - m.p*m.p - adv m.X m.p

def divisor := (fun _ => (2:ℝ))*(m.H*m.H+m.K*m.K)

structure Valid (x : Point) : Prop where
  hx : Horizontal m.N m.X m.s x
  hy : Horizontal m.N m.Y m.s x
  bH : Basic m.N x m.H
  bK : Basic m.N x m.K
  bP : Basic m.N x m.P
  bQ : Basic m.N x m.Q
  anA : AnalyticAt ℝ m.A x
  anB : AnalyticAt ℝ m.B x
  anU : AnalyticAt ℝ m.U x
  hp : m.p =ᶠ[𝓝 x] m.s*m.P + m.H
  hq : m.q =ᶠ[𝓝 x] m.s*m.Q + m.K
  Xs : adv m.X m.s =ᶠ[𝓝 x] (fun _ => (2:ℝ))*(m.s*m.A)
  Ys : adv m.Y m.s =ᶠ[𝓝 x] (fun _ => (2:ℝ))*(m.s*m.B)
  row₁ : ∀ᶠ y in 𝓝 x, m.realRow y = 2*m.H y*m.A y-2*m.K y*m.B y
  row₂ : ∀ᶠ y in 𝓝 x, m.imagRow y = 2*m.K y*m.A y+2*m.H y*m.B y
  square : ∀ᶠ y in 𝓝 x, 4*m.U y*(m.gauss y-m.U y) = 3*m.twist y^2
  transport : ∀ᶠ y in 𝓝 x, 3*m.s y*adv m.N m.U y = 3*m.radial y+m.gauss y-m.U y

variable {m} {x : Point}

namespace Valid

lemma near (h : m.Valid x) : ∀ᶠ y in 𝓝 x, m.Valid y := by
  filter_upwards [h.hx.near,h.hy.near,h.bH.near,h.bK.near,h.bP.near,h.bQ.near,
    h.anA.eventually_analyticAt,h.anB.eventually_analyticAt,h.anU.eventually_analyticAt,
    eventually_eventually_nhds.mpr h.hp,eventually_eventually_nhds.mpr h.hq,
    eventually_eventually_nhds.mpr h.Xs,eventually_eventually_nhds.mpr h.Ys,
    eventually_eventually_nhds.mpr h.row₁,eventually_eventually_nhds.mpr h.row₂,
    eventually_eventually_nhds.mpr h.square,eventually_eventually_nhds.mpr h.transport]
    with y a b c d e f g i j k l n o p q r s
  exact ⟨a,b,c,d,e,f,g,i,j,k,l,n,o,p,q,r,s⟩

lemma gp (h : m.Valid x) : Grade m.N x 1 m.p (m.P x) :=
  (((h.hx.grade.mul h.bP.grade).add h.bH.grade.raise).adjust (by ring)).congr h.hp.symm

lemma gq (h : m.Valid x) : Grade m.N x 1 m.q (m.Q x) :=
  (((h.hx.grade.mul h.bQ.grade).add h.bK.grade.raise).adjust (by ring)).congr h.hq.symm

lemma row_real (h : m.Valid x) :
    Grade m.N x 2 m.realRow (m.P x ^2-m.Q x ^2) := by
  have hb := (h.hx.basic h.bP).sub (h.hy.basic h.bQ)
  have hi := (h.hx.grade.mul hb.grade).raise
  have he := (hi.add ((h.hx.basic h.bH).grade.pad (show 0 < 2 by decide))).sub
    ((h.hy.basic h.bK).grade.pad (show 0 < 2 by decide))
  exact (((he.add (h.gp.mul h.bH.grade).raise).add (h.gp.mul h.gp)).sub
    (h.gq.mul h.gq)).adjust (by ring)

lemma row_imag (h : m.Valid x) :
    Grade m.N x 2 m.imagRow (2*m.P x*m.Q x) := by
  have hb := (h.hx.basic h.bQ).add (h.hy.basic h.bP)
  have hi := (h.hx.grade.mul hb.grade).raise
  have he := (hi.add ((h.hx.basic h.bK).grade.pad (show 0 < 2 by decide))).add
    ((h.hy.basic h.bH).grade.pad (show 0 < 2 by decide))
  exact ((he.add (h.gq.mul h.bH.grade).raise).add ((h.gp.mul h.gq).scale 2)).adjust (by ring)

end Valid

end Model

end Heat.Helmholtz.Fiber
