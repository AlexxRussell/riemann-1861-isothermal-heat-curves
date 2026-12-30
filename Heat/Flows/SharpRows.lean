module

public import Heat.Flows.SharpAction

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Sharp
open Quadratic FiniteHeat

variable {a b c : ℝ} {x p d w : Point} {B : Set Point} {I : Set ℝ}
    {f g : Scalar} {E : Point → Point → Prop} {s : ℝ}


/-- The two Lie derivatives along the fibre tangent are the symmetry
test. These are weaker conditions than annihilation of the labels. -/
def rows (f g : Scalar) (d w : Point) :=
  pair (Helmholtz.Z f g (action d w f)) (Helmholtz.Z f g (action d w g))

def evaluate (a b c : ℝ) (V : Point → Point) (x : Point) : ℝ :=
  8*(b*x 1*x 2*V x 0+a*c*x 0*x 2*V x 1+a*x 0*x 1*V x 2)

lemma eval_rows {h : Scalar} {V : Point → Point} (ha : AnalyticAt ℝ h x)
    (hd : Partials h (fun x => 2*V x 0) (fun x => 2*V x 1) (fun x => 2*V x 2)) :
    Helmholtz.Z (X a b) (Y c) h x = evaluate a b c V x := by
  have h₁ := Helmholtz.D_grad (Helmholtz.tangent (X a b) (Y c) x) ha
  change Helmholtz.Z (X a b) (Y c) h x = _ at h₁
  rw [h₁,hd.grad,tangent_eq,dot₃]
  simp [evaluate];ring

lemma rows_formula (a b c : ℝ) (d w : Point) :
    rows (X a b) (Y c) d w =
      pair (evaluate a b c (lhs a b d w)) (evaluate a b c (rhs c d w)) := by
  have he (f : Scalar) (x : Point) (h : AnalyticAt ℝ f x) : AnalyticAt ℝ (action d w f) x :=
    Helmholtz.anaDot (Helmholtz.anaMotion d w x) (Helmholtz.anaGrad h)
  have h₁ : Helmholtz.Z (X a b) (Y c) (action d w (X a b)) = evaluate a b c (lhs a b d w) :=
    funext fun x => eval_rows (he _ x ((data a b).analytic x)) (left_action a b d w)
  have h₂ : Helmholtz.Z (X a b) (Y c) (action d w (Y c)) = evaluate a b c (rhs c d w) :=
    funext fun x => eval_rows (he _ x ((D.y_data c).analytic x)) (right_action c d w)
  rw [rows,h₁,h₂]

end Sharp
end Heat.Flows
