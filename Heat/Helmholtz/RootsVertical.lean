module

public import Heat.Helmholtz.RootsDetect
public import Heat.Helmholtz.SingularEvaluate

@[expose] public section

/-! The horizontal mixed entries of the two Hessians and the vertical derivative of the Gram law. -/

noncomputable section
namespace Heat.Helmholtz.Roots
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

open Recovery (Harmonic)
open Singular (Vec3 Mat3 Ten3 part trans rad size)

open Recovery (Cube)
open Singular (Form bil contract skew shear horiz)

variable {R S : Cube} {A B P Q : Point} {z w a b c : ℂ}

open Recovery (Model Law System Rows Kernel)
open Null (germs)
open Line (evaluate)
open Singular (seed derivative pivot seed_dot)
open Umbilic (H walk)

variable {p : Point} {X Y : Model p} {M : Law}

open Umbilic (Vec walk_add walk_mul walk_dot speed_diff)
open Singular (kill_row)

def leanA (X : Model p) := H X.a X.field (Line.grad X.b)
def leanB (X : Model p) := H X.b X.field (Line.grad X.b)
def driftA (X : Model p) := H X.a X.field (Line.grad X.a)
def driftB (X : Model p) := H X.b X.field (Line.grad X.a)
def tilt (X : Model p) :=
  leanA X ^ 2 - 2*X.V 0 0*leanA X*leanB X + X.U 0 0*leanB X ^ 2

lemma vertical (X : Model p) : walk X.field X.t = 2*leanB X := speed_diff _ _

lemma rate_ne (h : System M X) : evaluate p (leanB X) ≠ 0 := by
  have hh := (h.rate.map (evaluate p)).ne_zero
  rw [vertical,map_mul] at hh
  exact right_ne_zero_of_mul hh

lemma slopeA (h : System M X) : driftA X = X.U 0 0 * leanB X := by
  have hh := speed_diff X.a X.field
  rw [Umbilic.speed,h.frame.first,walk_add,walk_mul,kill_row h.trackC,kill_row h.trackU,
    vertical] at hh
  unfold driftA
  apply mul_left_cancel₀ (Umbilic.two_ne p)
  linear_combination -hh

lemma slopeB (h : System M X) : leanA X + driftB X = 2*X.V 0 0 * leanB X := by
  have hh := walk_dot X.field (Line.grad X.a) (Line.grad X.b)
  rw [h.frame.mixed,walk_add,walk_mul,kill_row h.trackD,kill_row h.trackV,vertical,
    dotProduct_comm (Line.grad X.a)] at hh
  unfold leanA driftB H
  unfold leanB H at hh ⊢
  linear_combination -hh

lemma Root.slope (hz : Root X z) (h : System M X) :
    ↑(evaluate p (driftA X)) + z * ↑(evaluate p (driftB X)) +
    z * (↑(evaluate p (leanA X)) + z * ↑(evaluate p (leanB X))) = 0 := by
  have hh := congrArg Complex.ofReal (congrArg (evaluate p) (slopeB h))
  rw [slopeA h]
  simp only [map_mul,map_add,map_ofNat,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_ofNat]
    at hh ⊢
  unfold Root coeff pivot at hz
  linear_combination z*hh + ↑(evaluate p (leanB X))*hz

lemma Root.tilt_eq (hz : Root X z) :
    ↑(evaluate p (tilt X)) =
      (↑(evaluate p (leanA X)) + z * ↑(evaluate p (leanB X))) *
      (↑(evaluate p (leanA X)) + opp X z * ↑(evaluate p (leanB X))) := by
  simp only [tilt,map_pow,map_add,map_sub,map_mul,map_ofNat,Complex.ofReal_pow,
    Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_ofNat]
  unfold opp pivot
  unfold Root coeff pivot at hz
  linear_combination ↑(evaluate p (leanB X))^2 * hz

end Heat.Helmholtz.Roots
