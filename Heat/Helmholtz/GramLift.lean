module

public import Heat.Helmholtz.GramAxes

@[expose] public section

/-! The upper triangular frame determined by the two labels. A smooth
square root is taken only on the strictly regular locus. -/

noncomputable section
namespace Heat.Helmholtz.Fiber
open Flows Real Matrix Set Filter MeasureTheory
open scoped Topology ContDiff


def ratio (G : Field3) (i j : Fin 3) : Scalar := fun y => G y j / G y i

def size (a b : Scalar) := fun y => (gram a b y 0)⁻¹

def tilt (a b : Scalar) := ratio (gram a b) 0 1

def spread (a b : Scalar) := ratio (gram a b) 0 2 - tilt a b * tilt a b

def width (a b : Scalar) := fun y => √(spread a b y)

def triad (a b : Scalar) : Triad :=
  ⟨fun y => Axes.X (gradient a y) (size a b y),
    fun y => Axes.Y (gradient a y) (gradient b y) (size a b y) (tilt a b y) (width a b y),
    fun y => Axes.V (gradient a y) (gradient b y) (size a b y) (width a b y),size a b⟩

variable {a b : Scalar} {x : Point}

lemma gram_det (hr : regular a b x) :
    0 < gram a b x 0 * gram a b x 2 - (gram a b x 1)^2 :=
  determinant hr

lemma gram_pos (hr : regular a b x) : 0 < gram a b x 0 := regular_positive hr

lemma spread_pos (hr : regular a b x) : 0 < spread a b x := by
  have hh : spread a b x = (gram a b x 0 * gram a b x 2 - (gram a b x 1)^2) /
      (gram a b x 0)^2 := by
    simp only [spread,tilt,ratio,Pi.sub_apply,Pi.mul_apply]
    have hn := (gram_pos hr).ne'
    field_simp
  rw [hh]
  exact div_pos (gram_det hr) (pow_pos (gram_pos hr) _)

lemma width_pos (hr : regular a b x) : 0 < width a b x :=
  Real.sqrt_pos.mpr (spread_pos hr)

lemma axes (hr : regular a b x) :
    Axes (gradient a x) (gradient b x) (size a b x) (tilt a b x) (width a b x) := by
  refine ⟨inv_pos.mpr (gram_pos hr),(width_pos hr).ne',inv_mul_cancel₀ (gram_pos hr).ne',?_,?_⟩
  · change (gram a b x 0)⁻¹ * gram a b x 1 = gram a b x 1 / gram a b x 0
    rw [div_eq_inv_mul]
  change (gram a b x 0)⁻¹ * gram a b x 2 = _ + (√(spread a b x))^2
  rw [Real.sq_sqrt (spread_pos hr).le]
  simp only [spread,Pi.sub_apply,Pi.mul_apply,tilt,ratio,div_eq_inv_mul]
  ring

lemma adv_triad (a b f : Scalar) (x : Point) :
    adv (triad a b).V f x = size a b x / width a b x * Z a b f x :=
  D_vec_smul _ _ _ _

structure Submersion (a b : Scalar) (x : Point) : Prop where
  aa : AnalyticAt ℝ a x
  ab : AnalyticAt ℝ b x
  reg : regular a b x

namespace Submersion

lemma near (h : Submersion a b x) : ∀ᶠ y in 𝓝 x, Submersion a b y := by
  filter_upwards [h.aa.eventually_analyticAt,h.ab.eventually_analyticAt,
    (anaTangent h.aa h.ab).continuousAt.eventually_ne h.reg] with y a b c
  exact ⟨a,b,c⟩

lemma frame (h : Submersion a b x) :
    Scaled ((triad a b).X x) ((triad a b).Y x) ((triad a b).V x) ((triad a b).s x) :=
  (axes h.reg).frame

lemma aG (h : Submersion a b x) : AnalyticAt ℝ (gram a b) x :=
  anaGram h.aa h.ab

lemma as' (h : Submersion a b x) : AnalyticAt ℝ (size a b) x :=
  anaInv (anaCoord h.aG 0) (gram_pos h.reg).ne'

lemma aRatio (h : Submersion a b x) (j : Fin 3) :
    AnalyticAt ℝ (ratio (gram a b) 0 j) x :=
  anaDiv (anaCoord h.aG j) (anaCoord h.aG 0) (gram_pos h.reg).ne'

lemma aTilt (h : Submersion a b x) : AnalyticAt ℝ (tilt a b) x := h.aRatio _

lemma aSpread (h : Submersion a b x) : AnalyticAt ℝ (spread a b) x :=
  (h.aRatio _).sub (h.aTilt.mul h.aTilt)

lemma aWidth (h : Submersion a b x) : AnalyticAt ℝ (width a b) x :=
  anaSqrt h.aSpread (spread_pos h.reg).ne'

lemma aFactor (h : Submersion a b x) :
    AnalyticAt ℝ (fun y => size a b y / width a b y) x :=
  anaDiv h.as' h.aWidth (width_pos h.reg).ne'

lemma ax (h : Submersion a b x) : AnalyticAt ℝ (triad a b).X x :=
  anaSmul h.as' (anaGrad h.aa)

lemma ay (h : Submersion a b x) : AnalyticAt ℝ (triad a b).Y x :=
  anaSmul h.aFactor (anaSub (anaGrad h.ab) (anaSmul h.aTilt (anaGrad h.aa)))

lemma av (h : Submersion a b x) : AnalyticAt ℝ (triad a b).V x :=
  anaSmul h.aFactor (anaTangent h.aa h.ab)

lemma basic {f : Scalar} (ha : AnalyticAt ℝ f x) (hz : ∀ᶠ y in 𝓝 x, Z a b f y = 0) :
    Basic (triad a b).V x f :=
  ⟨ha,hz.mono fun y hy => (adv_triad a b f y).trans (by rw [hy,mul_zero]; rfl)⟩

lemma labels (h : Submersion a b x) (hu : Basic (triad a b).V x (tilt a b))
    (hv : Basic (triad a b).V x (width a b)) :
    (triad a b).Labels a b (tilt a b) (width a b) x :=
  ⟨h.ax,h.ay,h.av,h.as',h.near.mono fun _ hy => hy.frame,
    basic h.aa (h.near.mono fun _ hy => Z_left b hy.aa),
    basic h.ab (h.near.mono fun _ hy => Z_right a hy.ab),
    hu,hv,(width_pos h.reg).ne',
    h.near.mono fun _ hy => (D_grad _ hy.aa).trans (axes hy.reg).xa,
    h.near.mono fun _ hy => (D_grad _ hy.aa).trans (axes hy.reg).ya,
    h.near.mono fun _ hy => (D_grad _ hy.ab).trans (axes hy.reg).xb,
    h.near.mono fun _ hy => (D_grad _ hy.ab).trans (axes hy.reg).yb⟩

end Submersion

end Heat.Helmholtz.Fiber
