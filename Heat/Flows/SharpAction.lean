module

public import Heat.Flows.SharpDiagonal

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Sharp
open Quadratic FiniteHeat

variable {a b c : ℝ} {x p d w : Point} {B : Set Point} {I : Set ℝ}
    {f g : Scalar} {E : Point → Point → Prop} {s : ℝ}


/-- The derivative of a label under a translation and a rotation. -/
def action (d w : Point) (f : Scalar) (x : Point) :=
  Helmholtz.motion d w x ⬝ᵥ gradient f x

def lhs (a b : ℝ) (d w x : Point) : Point :=
  ![a*d 0+(a+b)*w 1*x 2-a*w 2*x 1,-a*w 2*x 0-b*w 0*x 2,
    -b*d 2+(a+b)*w 1*x 0-b*w 0*x 1]

def rhs (c : ℝ) (d w x : Point) : Point :=
  ![w 2*x 1+c*w 1*x 2,d 1+w 2*x 0-(1+c)*w 0*x 2,
    -c*d 2-(1+c)*w 0*x 1+c*w 1*x 0]

lemma left_action (a b : ℝ) (d w : Point) : Partials (action d w (X a b))
    (fun x => 2*lhs a b d w x 0) (fun x => 2*lhs a b d w x 1)
    (fun x => 2*lhs a b d w x 2) := by
  have he : action d w (X a b) = fun x =>
      2*(a*d 0*x 0-b*d 2*x 2+(a+b)*w 1*x 0*x 2-a*w 2*x 0*x 1-b*w 0*x 1*x 2) := by
    funext x
    rw [action,(dx a b).grad,dot₃]
    simp [Helmholtz.motion,cross_apply];ring
  rw [he]
  constructor <;> funext p <;> apply coordinate_of_deriv <;>
    simp [Function.update,lhs] <;> compute_derivative

lemma right_action (c : ℝ) (d w : Point) : Partials (action d w (Y c))
    (fun x => 2*rhs c d w x 0) (fun x => 2*rhs c d w x 1) (fun x => 2*rhs c d w x 2) := by
  have he : action d w (Y c) = fun x =>
      2*(d 1*x 1-c*d 2*x 2+w 2*x 0*x 1-(1+c)*w 0*x 1*x 2+c*w 1*x 0*x 2) := by
    funext x
    rw [action,(D.dy c).grad,dot₃]
    simp [Helmholtz.motion,cross_apply];ring
  rw [he]
  constructor <;> funext p <;> apply coordinate_of_deriv <;>
    simp [Function.update,rhs] <;> compute_derivative

end Sharp
end Heat.Flows
