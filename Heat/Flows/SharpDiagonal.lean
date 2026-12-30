module

public import Heat.Flows.QuadraticHeat
public import Heat.Flows.SixQuadratic
public import Heat.Helmholtz.Killing

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Sharp
open Quadratic FiniteHeat

variable {a b c : ℝ} {x p d w : Point} {B : Set Point} {I : Set ℝ}
    {f g : Scalar} {E : Point → Point → Prop} {s : ℝ}


/-- One notation for the marked definite example, the two indefinite
examples and the general diagonal case in arbitrary first-label units. -/
def X (a b : ℝ) (x : Point) := a*x 0^2-b*x 2^2
abbrev Y := D.y

lemma dx (a b : ℝ) : Partials (X a b)
    (fun p => 2*a*p 0) (fun _ => 0) (fun p => -2*b*p 2) := by
  unfold X
  constructor <;> funext p <;> apply coordinate_of_deriv <;>
    simp [Function.update] <;> compute_derivative

lemma data (a b : ℝ) : OfDegreeTwo (X a b) (2*(a-b)) := by
  refine ⟨by unfold X; fun_prop,fun p => ?_,fun p q => ?_⟩
  · have h := (dx a b).trace (x := p)
      (r := 2*a) (s := 0) (t := -2*b)
      (by apply coordinate_of_deriv; simp [Function.update]; compute_derivative)
      (by apply coordinate_of_deriv; exact hasDerivAt_const _ _)
      (by apply coordinate_of_deriv; simp [Function.update]; compute_derivative)
    rw [h];ring
  · refine ⟨X a b (q-p) - X a b 0 - ((X a b (q-p) - X a b (p-q)) / 2),fun t => ?_⟩
    unfold X
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    ring

def direction (a b c : ℝ) : Point := ![4*b*(a+b),4*b*c,4*c*(1+c)]

def det (A : Point) := A 0*A 2 - (A 1)^2

theorem gr (a b c : ℝ) (x : Point) : gram (X a b) (Y c) x =
    ![4*a*X a b x,0,4*Y c x] + x 2^2 • direction a b c := by
  rw [gram_entries (dx a b) (D.dy c)]
  apply three_coords <;> simp only [Matrix.cons_val,X,Y,D.y,direction,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> ring

theorem fibre_type (a b c : ℝ) :
    det (direction a b c) = 16*b*c*(a+b+a*c) := by
  simp [det,direction];ring

theorem tangent_eq (a b c : ℝ) (x : Point) :
    Helmholtz.tangent (X a b) (Y c) x =
      ![4*b*x 1*x 2,4*a*c*x 0*x 2,4*a*x 0*x 1] := by
  rw [Helmholtz.tangent,(dx a b).grad,(D.dy c).grad]
  apply three_coords <;> simp [cross_apply] <;> ring

lemma regular_xy (ha : a ≠ 0) (hx : x 0 ≠ 0) (hy : x 1 ≠ 0) :
    regular (X a b) (Y c) x := by
  change Helmholtz.tangent _ _ _ ≠ _
  rw [tangent_eq]
  intro he
  have ht := congrFun he 2
  simp [ha,hx,hy] at ht

end Sharp
end Heat.Flows
