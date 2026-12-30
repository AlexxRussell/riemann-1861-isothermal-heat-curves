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


variable {l n : ℝ}

def start (a b c l n : ℝ) := quadraticForm 1 (l/2) 0 0 n (X a b) (Y c)
def U (a b c l : ℝ) := 12*a-4*b + 2*l*(1-c)
def V (a b l : ℝ) := 2*l*(a-b)
def speed (a b c l n : ℝ) (x : Point) :=
  U a b c l * X a b x + V a b l * Y c x + 2*n*(1-c)
def last (a b c l : ℝ) := U a b c l*(a-b)+V a b l*(1-c)
def polynomial (a b c l n : ℝ) :=
  heatPoly (start a b c l n) (speed a b c l n) (last a b c l)

def jac (a b c l n : ℝ) (x : Point) :=
  (2*X a b x+l*Y c x)*V a b l-(l*X a b x+n)*U a b c l

lemma lap_start (hl : a+b+l*c = 0) (n : ℝ) (x : Point) :
    laplacian (start a b c l n) x = speed a b c l n x := by
  rw [start,quadratic_lap (data a b) (D.y_data c),gr]
  simp only [speed,U,V,coeff,Y,direction,Matrix.cons_val,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  linear_combination 8*b*x 2^2*hl

lemma lap_speed (a b c l n : ℝ) (x : Point) :
    laplacian (speed a b c l n) x = 2*last a b c l := by
  unfold speed
  rw [lap_affine (data a b).smooth.contDiffAt (D.y_data c).smooth.contDiffAt,
    (data a b).lap,(D.y_data c).lap]
  unfold last
  ring

lemma chain_reg (a b c l n : ℝ) (x : Point) :
    regular (start a b c l n) (speed a b c l n) x ↔
      jac a b c l n x ≠ 0 ∧ regular (X a b) (Y c) x := by
  have hx := (data a b).smooth.differentiable (by decide)
  have hy := (D.y_data c).smooth.differentiable (by decide)
  have hg := (quadratic_first hx hy 1 (l/2) 0 0 n).grad x
  have hf := grad_affine (hx x) (hy x) (U a b c l) (V a b l) (2*n*(1-c))
  unfold start speed
  rw [regular_transform hg hf]
  simp [jac,Y,coeff,show 2*(l/2) = l by ring]

theorem polynomial_witness (hl : a+b+l*c = 0)
    (hr : ∀ x ∈ B, regular (X a b) (Y c) x)
    (hj : ∀ x ∈ B, jac a b c l n x ≠ 0) :
    Witness (X a b) (Y c) B (polynomial a b c l n) := by
  have hx := (data a b).smooth
  have hy := (D.y_data c).smooth
  exact heatPoly_witness (quadratic_smooth hx hy _ _ _ _ _)
    (((contDiff_const.mul hx).add (contDiff_const.mul hy)).add contDiff_const)
    (lap_start hl n) (lap_speed a b c l n)
    (basic_combination (h := fun r s => 1*r^2 + 2*(l/2)*r*s + 0*s^2 + 0*r + n*s))
    (basic_combination (h := fun r s => U a b c l*r+V a b l*s+2*n*(1-c)))
    (fun _ hx => (chain_reg _ _ _ _ _ _).mpr ⟨hj _ hx,hr _ hx⟩)

end Sharp
end Heat.Flows
