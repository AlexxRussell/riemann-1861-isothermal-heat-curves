module

public import Heat.Helmholtz.WitnessDriftModes

@[expose] public section

/-! The exponential variable parameterizes both speeds along the common fibre. -/

noncomputable section
namespace Heat.Helmholtz.Witness
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

variable {x p : Point} {U : Set Point} {μ ν σ : ℝ}
  {a b c u v f g : Scalar}

namespace Drift

lemma unit_TR (p : Point) : T p * R p = 1 := by
  unfold T E R
  rw [← mul_pow,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_pow]

lemma trigonometry (p : Point) :
    (sin (p 0)^2 + cos (p 0)^2)*(sin (p 1)^2 + cos (p 1)^2) = 1 := by
  rw [sin_sq_add_cos_sq,sin_sq_add_cos_sq,mul_one]

lemma left_speed (p : Point) : Flows.gram A B p 0 = T p - B p^2 * R p := by
  rw [Flows.gram,dA.grad]
  simp only [Matrix.cons_val,dot₃,A,B,T]
  have ht := unit_TR p
  unfold T at ht
  linear_combination E p^2 * trigonometry p +
    (E p * sin (p 0) * sin (p 1))^2 * ht

lemma right_speed (p : Point) : Flows.gram A B p 2 = T p^2 + 3 * B p^2 - A p^2 * T p := by
  rw [Flows.gram,dB.grad]
  simp only [Matrix.cons_val,dot₃,A,B,T]
  linear_combination E p^4 * trigonometry p

def S (p : Point) := 2 * tangent A B p 2
def P (p : Point) := T p + B p^2 * R p
def Q (p : Point) := 2*T p^2 - A p^2 * T p

lemma anaA (p : Point) : AnalyticAt ℝ A p :=
  Reg.eigen_analytic isOpen_univ (first_mode.onSet univ) p (mem_univ _)

lemma anaB (p : Point) : AnalyticAt ℝ B p :=
  Reg.eigen_analytic isOpen_univ (second_mode.onSet univ) p (mem_univ _)

lemma alongA : Along (tangent A B) A (fun _ => 0) :=
  ⟨anaA,fun p => by rw [D_grad _ (anaA p),tangent,dot_self_cross]⟩

lemma alongB : Along (tangent A B) B (fun _ => 0) :=
  ⟨anaB,fun p => by rw [D_grad _ (anaB p),tangent,dot_cross_self]⟩

lemma alongT : Along (tangent A B) T (fun p => S p * T p) :=
  (Along.coord _ 2).exp.sq.change fun p => by rw [S,T,E];ring

lemma alongR : Along (tangent A B) R (fun p => -(S p) * R p) := by
  have h : Along (tangent A B) (fun p => -p 2) (fun p => -(tangent A B p 2)) := by
    simpa only [neg_mul,one_mul] using (Along.coord (tangent A B) 2).times (-1)
  exact h.exp.sq.change fun p => by rw [S,R];ring

end Drift

end Heat.Helmholtz.Witness
