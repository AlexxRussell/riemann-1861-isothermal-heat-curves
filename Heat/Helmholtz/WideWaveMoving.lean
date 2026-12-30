module

public import Heat.Helmholtz.WideWaveSlope

@[expose] public section

/-! A varying slope makes the cubic a nonzero product of three linear factors on the null cone. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace WideWave
open Null (germs)
open Line (evaluate vanish)
open Conic (RingC form_add form_zero form_C form_X deg_mul)
open Module (finrank)
open Polynomial
open scoped Polynomial
variable {p : Point} {P Q K : RingC} {u v : germs p} {n : ℕ}
open scoped Line
open Conic (coord coord_degree spot direction spot_mul Direction Isotropic alongC ray)
open Complex (I)
variable {A B V : Fin 3 → germs p} {u₀ v₀ : Point}
variable {a b c : Scalar} {B₀ : Set Point} {μ ν σ r : ℝ}
open Line (pack)
open Fiber.Envelope (slope_ana shear)

lemma point_front (ha : AnalyticAt ℝ a p) (hb : AnalyticAt ℝ b p) :
    point (first (Null.atPoint ha) (Null.atPoint hb)) =
      (wedge a b p 0 + wedge a b p 0) • gradient a p + wedge a b p 1 • gradient b p := by
  rw [first,front,at_minor ha hb,Line.grad_at,Line.grad_at]
  funext i
  simp only [point,Function.comp_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_add,map_mul]
  rfl

lemma rank_one_cubic (h : B = u • A) :
    cubic A B = (linear A)^2 * linear (Line.grad u) := by
  rw [cubic,h,coded_smul,fst_times,snd_times,snd_mark,coded_fst]
  ring

lemma moving (ha : AnalyticAt ℝ a p) (hb : AnalyticAt ℝ b p)
    (hp : wedge a b p 0 ≠ 0) (hd : ∀ᶠ y in 𝓝 p, disc (wedge a b y) = 0)
    (hg : gradient (Fiber.Envelope.slope a b) p ≠ 0) :
    Clear (Null.atPoint ha) (Null.atPoint hb) := by
  have hr : regular a b p := first_regular (wedge_first
    (fun he => hp (by rw [he];rfl)))
  apply clear_of_cubic ha hb hr
  rw [rank_one_cubic (singular_relation ha hb hp hd)]
  refine mul_ne_zero (pow_ne_zero _ (linear_nonzero ?_)) (linear_nonzero ?_)
  · rw [point_front ha hb]
    intro he
    have hh := (LinearIndependent.pair_iff.mp
      (crossProduct_ne_zero_iff_linearIndependent.mp hr) _ _ he).1
    exact hp (by linarith)
  rw [Line.grad_at]
  exact hg

end WideWave

end Heat.Helmholtz.Rational
