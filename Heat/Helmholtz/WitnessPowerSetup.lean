module

public import Heat.Helmholtz.WitnessDriftRegular

@[expose] public section

/-! Power graphs with base function exp(x)y. Conjugate the second equation by exp(kx). -/

noncomputable section
namespace Heat.Helmholtz.Witness
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

variable {x p : Point} {U : Set Point} {μ ν σ : ℝ}
  {a b c u v f g : Scalar}

namespace Power

abbrev A := Flows.Cubic.A

def E (k : ℕ) (p : Point) := exp (p 0) ^ k
def B (k : ℕ) (F : Scalar) (p : Point) := E k p * F p
def C (k : ℕ) (F : Scalar) (p : Point) := A p ^ (k+1) + A p * B k F p
def slope (k : ℕ) (F : Scalar) (p : Point) := (k+1 : ℝ) * A p ^ k + B k F p

structure Profile (k : ℕ) (F P Q T : Scalar) : Prop where
  degree : 2 ≤ k
  smooth : ContDiff ℝ 2 F
  deriv : Partials F P Q T
  trace : ∀ x, laplacian F x + 2*k*P x = 0
  complete : ∀ x, 2*(x 1 * P x + Q x) + k*(k+1 : ℝ)*x 1^(k-1) = 0

variable {k : ℕ} {F P Q T : Scalar}

lemma E_ne (k : ℕ) (p : Point) : E k p ≠ 0 := pow_ne_zero _ (Real.exp_ne_zero _)

lemma E_partials (k : ℕ) :
    Partials (E k) (fun p => k * E k p) (fun _ => 0) (fun _ => 0) := by
  have he : E k = fun p => Real.exp (k * p 0 : ℝ) :=
    funext fun p => (exp_natCast_mul k (p 0)).symm
  rw [he]
  constructor <;> funext p <;> apply coordinate_of_deriv <;>
    simp only [Function.update_self,Function.update_of_ne (show (0:Fin 3) ≠ 1 by decide),
      Function.update_of_ne (show (0:Fin 3) ≠ 2 by decide)] <;> compute_derivative

lemma E_mode (k : ℕ) : Eigen (E k) ((k:ℝ)^2) := by
  refine ⟨by unfold E;fun_prop,fun p => ?_⟩
  have he : E k = fun p => Real.exp (k * p 0 : ℝ) :=
    funext fun p => (exp_natCast_mul k (p 0)).symm
  have h := (E_partials k).trace (x:=p) (r:=(k:ℝ)^2 * E k p) (s:=0) (t:=0)
    (by rw [he];apply coordinate_of_deriv;simp [Function.update];compute_derivative)
    (by simp [coordinate]) (by simp [coordinate])
  simpa using h

lemma Profile.gradient_B (h : Profile k F P Q T) (p : Point) :
    gradient (B k F) p = E k p • ![k*F p + P p,Q p,T p] := by
  unfold B
  rw [Heat.Weighted.grad_mul ((E_mode k).1.differentiable (by decide) p)
    (h.smooth.differentiable (by decide) p),(E_partials k).grad,h.deriv.grad]
  funext i
  fin_cases i <;> simp
  ring

lemma Profile.second (h : Profile k F P Q T) : Eigen (B k F) ((k:ℝ)^2) := by
  refine ⟨(E_mode k).1.mul h.smooth,fun p => ?_⟩
  unfold B
  rw [Heat.Weighted.lap_mul (E_mode k).1.contDiffAt h.smooth.contDiffAt,
    (E_mode k).2,(E_partials k).grad,h.deriv.grad]
  simp only [Matrix.cons_val,dot₃]
  linear_combination E k p * h.trace p

end Power

end Heat.Helmholtz.Witness
