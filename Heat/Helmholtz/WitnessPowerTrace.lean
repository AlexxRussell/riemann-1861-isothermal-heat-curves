module

public import Heat.Helmholtz.WitnessPowerSetup

@[expose] public section

/-! Force the third eigenvalue by a single first-order equation on the even polynomial. -/

noncomputable section
namespace Heat.Helmholtz.Witness
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

variable {x p : Point} {U : Set Point} {μ ν σ : ℝ}
  {a b c u v f g : Scalar}

namespace Power

variable {k : ℕ} {F P Q T : Scalar}


lemma monomial (k : ℕ) :
    deriv (fun t : ℝ => t^(k+1)) = fun t => (k+1:ℝ)*t^k := by
  funext t
  simp

lemma monomial₂ (k : ℕ) : deriv (deriv (fun z : ℝ => z^(k+1))) =
    fun z => (k+1:ℝ)*k*z^(k-1) := by
  rw [monomial]
  funext t
  simp
  ring

lemma lap_power (k : ℕ) (p : Point) :
    laplacian (fun x => A x ^ (k+1)) p =
      (k+1:ℝ)^2 * A p^(k+1) + k*(k+1:ℝ)*A p^(k-1)*E 2 p := by
  change laplacian ((fun t : ℝ => t^(k+1)) ∘ A) p = _
  rw [Heat.Weighted.lap_scalar Flows.Cubic.mode_A.1.contDiffAt
    (show ContDiffAt ℝ 2 (fun z : ℝ => z^(k+1)) (A p) by fun_prop),
    monomial₂,monomial,Flows.Cubic.mode_A.2,Flows.Cubic.dA.grad,dot₃]
  simp only [Matrix.cons_val,A,E]
  cases k with
  | zero => norm_num
  | succ k =>
    simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,pow_succ]
    ring

lemma Profile.mixed (h : Profile k F P Q T) (p : Point) :
    2*(gradient A p ⬝ᵥ gradient (B k F) p) + k*(k+1:ℝ)*A p^(k-1)*E 2 p =
      2*k*A p*B k F p := by
  rw [h.gradient_B,Flows.Cubic.dA.grad,dot₃]
  simp only [Matrix.cons_val,Pi.smul_apply,smul_eq_mul,A,Flows.Cubic.A,B,E,mul_pow]
  have hx : exp (p 0)^k = exp (p 0)^(k-1) * exp (p 0) := by
    rw [← pow_succ,Nat.sub_add_cancel (le_trans (by decide : 1 ≤ 2) h.degree)]
  rw [hx]
  linear_combination exp (p 0)^(k-1)*exp (p 0)^2 * h.complete p

lemma Profile.third (h : Profile k F P Q T) : Eigen (C k F) ((k+1:ℝ)^2) := by
  have ha := Flows.Cubic.mode_A.1
  have hb := h.second.1
  refine ⟨(ha.pow _).add (ha.mul hb),fun p => ?_⟩
  unfold C
  rw [Heat.Weighted.lap_add (ha.pow (k+1)).contDiffAt (ha.mul hb).contDiffAt,
    lap_power,Heat.Weighted.lap_mul ha.contDiffAt hb.contDiffAt,
    Flows.Cubic.mode_A.2,h.second.2]
  linear_combination h.mixed p

end Power

end Heat.Helmholtz.Witness
