module

public import Heat.Helmholtz.ShapeDistance

@[expose] public section

/-! A complex function with a nonvanishing null gradient gives real-analytic submersion coordinates. -/

noncomputable section
namespace Heat.Helmholtz.Elliptic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff ComplexConjugate

open Null (germs diff)
open Line (evaluate)

variable {p : Point} {f g h k l m u v w z : Q p} {A B C D E F N T L : V p}
  {i j : Fin 3} {a b : germs p}

open Recovery (Model Law System Rows)
open Singular (Vec3 Mat3)
open Roots (vec mat)

variable {M : Law} {X Y : Model p} {U W : Umbilic.Vec p}

variable {Y₀ : V p}

open Singular (direction Components)
open Umbilic (walk speed)

open Flows.Hol (coords harmonicAt gradC)
open Bivariate (step)

variable {q : Labels} {j : ℂ → ℂ} {w₀ : ℂ} {R : Labels → ℝ} {σ : ℝ}

open Recovery (pull pull_at table table_at table_tracks binary)

variable {x y : Scalar} {d : ℂ → ℂ}

def ComplexCoordinate (u : Q p) := G u ⬝ᵥ G u = 0 ∧ value (G u) ≠ 0

lemma ComplexCoordinate.square (h : ComplexCoordinate u) :
    Umbilic.speed u.re = Umbilic.speed u.im ∧ walk (Line.grad u.re) u.im = 0 := by
  have hr := congrArg QuadraticAlgebra.re h.1
  have hi := congrArg QuadraticAlgebra.im h.1
  simp only [dotProduct,Fin.sum_univ_three,QuadraticAlgebra.re_add,QuadraticAlgebra.im_add,
    QuadraticAlgebra.re_zero,QuadraticAlgebra.im_zero,G_re,G_im,real_mul,imag_mul] at hr hi
  simp only [Umbilic.speed,walk,dotProduct,Fin.sum_univ_three]
  constructor
  · linear_combination hr
  apply mul_left_cancel₀ (Umbilic.two_ne p)
  linear_combination hi

lemma ComplexCoordinate.nonzero (h : ComplexCoordinate u) :
    IsUnit (Umbilic.speed u.im) := by
  apply Recovery.unit
  intro hz
  have hv (a : germs p) (ha : evaluate p (Umbilic.speed a) = 0) : Singular.seed (Line.grad a) = 0 := by
    rw [Umbilic.speed,Singular.seed_dot] at ha
    exact dotProduct_self_eq_zero.mp ha
  have hr := hv u.re (by rw [h.square.1,hz])
  have hi := hv u.im hz
  apply h.2
  funext i
  apply Complex.ext
  · exact congrFun hr i
  exact congrFun hi i

lemma ComplexCoordinate.independent (h : ComplexCoordinate u) :
    IsUnit (transverse u ⬝ᵥ transverse u) := by
  have he : Line.grad u.re ⬝ᵥ Line.grad u.im = 0 := h.square.2
  rw [transverse,direction,cross_dot_cross,he,zero_mul,sub_zero]
  change IsUnit (Umbilic.speed u.re * Umbilic.speed u.im)
  rw [h.square.1]
  exact h.nonzero.mul h.nonzero

lemma ComplexCoordinate.chart (h : ComplexCoordinate u) : ∃ x y, Chart u x y :=
  chart_of_independent h.independent

end Heat.Helmholtz.Elliptic
