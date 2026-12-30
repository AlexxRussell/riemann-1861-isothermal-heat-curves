module

public import Heat.Helmholtz.WitnessWedge

@[expose] public section

/-! The exponential cylinder triple and its fixed-direction quadratic completion. -/

noncomputable section
namespace Heat.Helmholtz.Witness
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

variable {x p : Point} {U : Set Point} {μ ν σ : ℝ}
  {a b c u v f g : Scalar}

namespace Cylinder

def X (p : Point) := exp (p 0) + exp (-p 0)
def Y (p : Point) := exp (p 1)
def Z (p : Point) := exp (p 2)
def L (p : Point) := exp (p 0) - exp (-p 0)

def A (p : Point) := X p + Y p + Z p
def B (p : Point) := X p ^ 2 - 2 + Y p ^ 2 + Z p ^ 2
def C (p : Point) := A p ^ 2 - B p - 2

lemma dA : Partials A L Y Z := by
  unfold A X L Y Z
  constructor <;> funext p <;> apply coordinate_of_deriv <;>
    simp [Function.update] <;> compute_derivative

lemma dB : Partials B (fun p => 2*X p*L p) (fun p => 2*Y p^2) (fun p => 2*Z p^2) := by
  constructor
  · funext p
    rw [show 2 * X p * L p = 2*exp (p 0)^2-2*exp (-p 0)^2 by unfold X L;ring]
    apply coordinate_of_deriv
    simp [Function.update,B,X,Y,Z]
    compute_derivative
  · funext p;apply coordinate_of_deriv;simp [Function.update,B,X,Y,Z];compute_derivative
  funext p;apply coordinate_of_deriv;simp [Function.update,B,X,Y,Z];compute_derivative

lemma dC : Partials C (fun p => 2*L p*(Y p+Z p)) (fun p => 2*Y p*(X p+Z p))
    (fun p => 2*Z p*(X p+Y p)) := by
  unfold C B A X L Y Z
  constructor <;> funext p <;> apply coordinate_of_deriv <;>
    simp [Function.update] <;> compute_derivative

lemma speed (p : Point) : L p ^ 2 = X p ^ 2 - 4 := by
  unfold X L
  have h : exp (p 0)*exp (-p 0) = 1 := by rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]
  linear_combination -4*h

lemma literal (p : Point) : B p = exp (2*p 0) + exp (-2*p 0) + exp (2*p 1) + exp (2*p 2) := by
  unfold B X Y Z
  rw [neg_mul,←mul_neg]
  simp only [two_mul,Real.exp_add]
  have h : exp (p 0)*exp (-p 0) = 1 := by rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]
  linear_combination 2*h

lemma first_mode : Eigen A 1 := by
  refine ⟨by unfold A X Y Z; fun_prop,fun p => ?_⟩
  rw [dA.lap,one_mul,A]
  apply congrArg₂ (·+·)
  · apply congrArg₂ (·+·)
    · apply coordinate_of_deriv
      simp [Function.update,L,X]
      compute_derivative
    apply coordinate_of_deriv
    simp [Function.update,Y]
    compute_derivative
  apply coordinate_of_deriv
  simp [Function.update,Z]
  compute_derivative

lemma second_mode : Eigen B 4 := by
  refine ⟨by unfold B X Y Z; fun_prop,fun p => ?_⟩
  have h := dB.trace (x:=p) (r:=2*L p^2+2*X p^2) (s:=4*Y p^2) (t:=4*Z p^2)
    (by apply coordinate_of_deriv; simp [Function.update,L,X]; compute_derivative)
    (by apply coordinate_of_deriv; simp [Function.update,Y]; compute_derivative)
    (by apply coordinate_of_deriv; simp [Function.update,Z]; compute_derivative)
  rw [h,B,speed]
  ring

lemma third_mode : Eigen C 2 := by
  refine ⟨by unfold C B A X Y Z; fun_prop,fun p => ?_⟩
  have h := dC.trace (x:=p) (r:=2*X p*(Y p+Z p)) (s:=2*Y p*(X p+Z p)) (t:=2*Z p*(X p+Y p))
    (by apply coordinate_of_deriv; simp [Function.update,L,X,Y,Z]; compute_derivative)
    (by apply coordinate_of_deriv; simp [Function.update,X,Y,Z]; compute_derivative)
    (by apply coordinate_of_deriv; simp [Function.update,X,Y,Z]; compute_derivative)
  rw [h,C,B,A]
  ring

lemma graph : Graph A B C (fun p => 2*A p) (fun _ => -1) 1 4 2 := by
  refine ⟨by norm_num,first_mode,second_mode,third_mode,fun p => ?_⟩
  rw [dC.grad,dA.grad,dB.grad,A]
  funext i
  fin_cases i <;> simp <;> ring

end Cylinder

end Heat.Helmholtz.Witness
