module

public import Heat.Helmholtz.WitnessIrreducible

@[expose] public section

/-! An orthogonal product with nonzero tangential drift of both speeds. -/

noncomputable section
namespace Heat.Helmholtz.Witness
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

variable {x p : Point} {U : Set Point} {μ ν σ : ℝ}
  {a b c u v f g : Scalar}

namespace Drift

def E (p : Point) := exp (p 2)
def T (p : Point) := E p ^ 2
def R (p : Point) := exp (-p 2) ^ 2

def A (p : Point) := E p * cos (p 0) * cos (p 1)
def B (p : Point) := T p * sin (p 0) * sin (p 1)
def C (p : Point) := A p * B p

lemma dA : Partials A (fun p => -E p * sin (p 0) * cos (p 1))
    (fun p => -E p * cos (p 0) * sin (p 1)) A := by
  unfold A E
  constructor <;> funext p <;> apply coordinate_of_deriv <;>
    simp [Function.update] <;> compute_derivative

lemma dB : Partials B (fun p => T p * cos (p 0) * sin (p 1))
    (fun p => T p * sin (p 0) * cos (p 1)) (fun p => 2*B p) := by
  unfold B T E
  constructor <;> funext p <;> apply coordinate_of_deriv <;>
    simp [Function.update] <;> compute_derivative

lemma orthogonal (p : Point) : gradient A p ⬝ᵥ gradient B p = 0 := by
  rw [dA.grad,dB.grad,dot₃]
  simp only [Matrix.cons_val,A,B]
  ring

lemma first_mode : Eigen A (-1) := by
  refine ⟨by unfold A E; fun_prop,fun p => ?_⟩
  have h := dA.trace (x:=p) (r:=-A p) (s:=-A p) (t:=A p)
    (by apply coordinate_of_deriv; simp [Function.update,A,E]; compute_derivative)
    (by apply coordinate_of_deriv; simp [Function.update,A,E]; compute_derivative)
    (by apply coordinate_of_deriv; simp [Function.update,A,E]; compute_derivative)
  rw [h]
  ring

lemma second_mode : Eigen B 2 := by
  refine ⟨by unfold B T E; fun_prop,fun p => ?_⟩
  have h := dB.trace (x:=p) (r:=-B p) (s:=-B p) (t:=4*B p)
    (by apply coordinate_of_deriv; simp [Function.update,B,T,E]; compute_derivative)
    (by apply coordinate_of_deriv; simp [Function.update,B,T,E]; compute_derivative)
    (by apply coordinate_of_deriv; simp [Function.update,B,T,E]; compute_derivative)
  rw [h]
  ring

lemma third_mode : Eigen C 1 := by
  refine ⟨first_mode.1.mul second_mode.1,fun p => ?_⟩
  rw [C,show C = fun q => A q * B q from rfl,
    Heat.Weighted.lap_mul first_mode.1.contDiffAt second_mode.1.contDiffAt,
    first_mode.2,second_mode.2,orthogonal]
  ring

lemma graph : Graph A B C B A (-1) 2 1 :=
  ⟨by norm_num,first_mode,second_mode,third_mode,fun p =>
    Heat.Weighted.grad_mul (first_mode.1.differentiable (by decide) p)
      (second_mode.1.differentiable (by decide) p)⟩

lemma branch (hu : U.Nonempty) : Branch.HasInverse U A B C :=
  bilinear_branch (f:=fun _ => 0) (fun _ => analyticAt_const) (fun _ => (zero_add _).symm) hu

end Drift

end Heat.Helmholtz.Witness
