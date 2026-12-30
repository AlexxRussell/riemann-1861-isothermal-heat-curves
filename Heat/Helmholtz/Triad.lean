module

public import Heat.Helmholtz.ScaledFrame

@[expose] public section

/-! The horizontal lifts and their vertical unit vector determine
all the connection coefficients by the metric and three brackets. -/

noncomputable section
namespace Heat.Helmholtz.Fiber
open Flows Real Matrix Set Filter MeasureTheory
open scoped Topology ContDiff


def metric (X Y : Field3) (x : Point) := X x ⬝ᵥ Y x

lemma koszul {X Y Z : Field3} {x : Point} (hx : AnalyticAt ℝ X x)
    (hy : AnalyticAt ℝ Y x) (hz : AnalyticAt ℝ Z x) :
    2*(adv X Y x ⬝ᵥ Z x) =
      adv X (metric Y Z) x + adv Y (metric X Z) x - adv Z (metric X Y) x +
      (bracket X Y x ⬝ᵥ Z x) - (bracket Y Z x ⬝ᵥ X x) + (bracket Z X x ⬝ᵥ Y x) := by
  unfold metric
  simp only [adv,bracket,Pi.sub_apply,sub_dotProduct,D_dot _ hy hz,
    D_dot _ hx hz,D_dot _ hx hy,dotProduct_comm (X x) (D _ _ _),
    dotProduct_comm (Y x) (D _ _ _)]
  ring

lemma anaBracket {X Y : Field3} {x : Point} (hx : AnalyticAt ℝ X x)
    (hy : AnalyticAt ℝ Y x) : AnalyticAt ℝ (bracket X Y) x :=
  (anaAdv hx hy).sub (anaAdv hy hx)

structure Triad where
  X : Field3
  Y : Field3
  V : Field3
  s : Scalar

namespace Triad

variable (m : Triad)

def p := metric (bracket m.V m.X) m.V
def q := metric (bracket m.V m.Y) m.V
def H := metric (bracket m.X m.Y) m.Y / m.s
def J := fun x => metric (bracket m.X m.Y) m.V x / (2*m.s x)

def rate (Z : Field3) := fun x => adv Z m.s x / (2*m.s x)
def A := m.rate m.X
def B := m.rate m.Y
def S := m.rate m.V

structure Shape (x : Point) : Prop where
  ax : AnalyticAt ℝ m.X x
  ay : AnalyticAt ℝ m.Y x
  av : AnalyticAt ℝ m.V x
  as' : AnalyticAt ℝ m.s x
  basis : ∀ᶠ y in 𝓝 x, Scaled (m.X y) (m.Y y) (m.V y) (m.s y)
  vx : ∀ᶠ y in 𝓝 x, bracket m.V m.X y = m.p y • m.V y
  vy : ∀ᶠ y in 𝓝 x, bracket m.V m.Y y = m.q y • m.V y
  xy : ∀ᶠ y in 𝓝 x, bracket m.X m.Y y =
    m.H y • m.Y y + (2*m.s y*m.J y) • m.V y

variable {m} {x : Point}

namespace Shape

lemma near (h : m.Shape x) : ∀ᶠ y in 𝓝 x, m.Shape y := by
  filter_upwards [h.ax.eventually_analyticAt,h.ay.eventually_analyticAt,
    h.av.eventually_analyticAt,h.as'.eventually_analyticAt,
    eventually_eventually_nhds.mpr h.basis,eventually_eventually_nhds.mpr h.vx,
    eventually_eventually_nhds.mpr h.vy,eventually_eventually_nhds.mpr h.xy]
    with y a b c d e f g i
  exact ⟨a,b,c,d,e,f,g,i⟩

lemma frame (h : m.Shape x) : Scaled (m.X x) (m.Y x) (m.V x) (m.s x) :=
  h.basis.self_of_nhds

lemma aRate (h : m.Shape x) {Z : Field3} (hz : AnalyticAt ℝ Z x) :
    AnalyticAt ℝ (m.rate Z) x :=
  (anaAdv hz h.as').div (analyticAt_const.mul h.as') (mul_ne_zero two_ne_zero h.frame.ne)

lemma rate_eq (h : m.Shape x) (Z : Field3) :
    adv Z m.s x = 2*m.s x*m.rate Z x :=
  (mul_div_cancel₀ _ (mul_ne_zero two_ne_zero h.frame.ne)).symm

lemma aA (h : m.Shape x) : AnalyticAt ℝ m.A x := h.aRate h.ax
lemma aB (h : m.Shape x) : AnalyticAt ℝ m.B x := h.aRate h.ay
lemma aS (h : m.Shape x) : AnalyticAt ℝ m.S x := h.aRate h.av

lemma sx (h : m.Shape x) : adv m.X m.s x = 2*m.s x*m.A x := h.rate_eq _
lemma sy (h : m.Shape x) : adv m.Y m.s x = 2*m.s x*m.B x := h.rate_eq _
lemma sv (h : m.Shape x) : adv m.V m.s x = 2*m.s x*m.S x := h.rate_eq _

lemma ap (h : m.Shape x) : AnalyticAt ℝ m.p x :=
  anaDot (anaBracket h.av h.ax) h.av

lemma aq (h : m.Shape x) : AnalyticAt ℝ m.q x :=
  anaDot (anaBracket h.av h.ay) h.av

lemma aH (h : m.Shape x) : AnalyticAt ℝ m.H x :=
  (anaDot (anaBracket h.ax h.ay) h.ay).div h.as' h.frame.ne

lemma aJ (h : m.Shape x) : AnalyticAt ℝ m.J x :=
  (anaDot (anaBracket h.ax h.ay) h.av).div (analyticAt_const.mul h.as')
    (mul_ne_zero two_ne_zero h.frame.ne)

end Shape

end Triad

end Heat.Helmholtz.Fiber
