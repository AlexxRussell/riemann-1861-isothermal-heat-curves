module

public import Heat.Helmholtz.RootsCast
public import Heat.Helmholtz.SingularBasic

@[expose] public section

/-! The characteristic roots, nonisotropic normals and the vertical rate. -/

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

def coeff (F : Rows p) (i j : ℕ) : ℝ := evaluate p (F i j)
def Root (X : Model p) (z : ℂ) :=
  z^2 + 2*↑(pivot X)*z + ↑(coeff X.U 0 0) = 0
def opp (X : Model p) (z : ℂ) := -2*↑(pivot X)-z
def axisA (X : Model p) := seed (Line.grad X.a)
def axisB (X : Model p) := seed (Line.grad X.b)
def formA (X : Model p) := derivative (Line.grad X.a)
def formB (X : Model p) := derivative (Line.grad X.b)
def normal (X : Model p) (z : ℂ) := arm (vec (axisA X)) (vec (axisB X)) z
def radius (X : Model p) (z : ℂ) := normal X z ⬝ᵥ normal X z
def area (X : Model p) := size (axisA X) (axisB X)

lemma opp_opp (X : Model p) (z : ℂ) : opp X (opp X z) = z := by
  simp [opp]

lemma Root.other (hz : Root X z) : Root X (opp X z) := by
  unfold Root at *
  unfold opp
  linear_combination hz

lemma Root.mul (hz : Root X z) : z * opp X z = ↑(coeff X.U 0 0) := by
  unfold Root at hz
  unfold opp
  linear_combination -hz

lemma Root.distinct (hz : Root X z) (hn : coeff X.U 0 0 ≠ (pivot X)^2) :
    z ≠ opp X z := by
  intro he
  apply hn
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow,← hz.mul]
  unfold opp at *
  linear_combination -(z+↑(pivot X))/2*he

lemma roots (X : Model p) : ∃ z, Root X z := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq
    ((↑(pivot X) : ℂ)^2-↑(coeff X.U 0 0)) zero_lt_two
  refine ⟨z-↑(pivot X),?_⟩
  unfold Root
  linear_combination hz

lemma area_ne (h : System M X) : area X ≠ 0 := by
  have hh := (h.frame.regular.map (evaluate p)).ne_zero
  rw [seed_dot,Singular.seed_cross] at hh
  exact hh

lemma regular (h : System M X) : size (vec (axisA X)) (vec (axisB X)) ≠ 0 := by
  rw [vec_size]
  exact Complex.ofReal_ne_zero.mpr (area_ne h)

lemma Root.radius_eq (hz : Root X z) (h : System M X) :
    radius X z = ↑(coeff X.C 0 0) + 2*z*↑(coeff X.D 0 0) := by
  simp only [radius,normal,arm,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,vec_dot,axisA,axisB,← seed_dot,dotProduct_comm (Line.grad X.b) (Line.grad X.a),
    h.frame.first,h.frame.mixed,h.frame.last,map_add,map_mul,Complex.ofReal_add,Complex.ofReal_mul]
  unfold coeff
  unfold Root coeff pivot at hz
  linear_combination ↑(evaluate p X.t)*hz

lemma Root.radius_ne (hz : Root X z) (h : System M X) : radius X z ≠ 0 := by
  intro he
  have hr := (h.frame.resultant.map (evaluate p)).ne_zero
  apply hr
  apply Complex.ofReal_injective
  rw [hz.radius_eq h] at he
  simp only [map_sub,map_add,map_pow,map_mul,map_ofNat,Complex.ofReal_add,Complex.ofReal_sub,
    Complex.ofReal_pow,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_zero]
  unfold coeff at he
  unfold Root coeff pivot at hz
  linear_combination (↑(evaluate p (X.C 0 0)) -
    (4*↑(evaluate p (X.V 0 0))+2*z)*↑(evaluate p (X.D 0 0)))*he +
    4*(↑(evaluate p (X.D 0 0)))^2*hz

end Heat.Helmholtz.Roots
