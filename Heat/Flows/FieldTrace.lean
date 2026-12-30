module

public import Heat.Flows.FieldPrincipal
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section

noncomputable section
namespace Heat.Flows
open Filter Set


namespace Spectral
open Polynomial Module


namespace Field
open Bivariate Heat.Helmholtz.Fiber.Order
open scoped Topology
variable {p q v : Labels}

open Reduced.Flat
variable {r s : PolyRow} {a b : GermRow p} {T : PolyMatrix} {V : GermTable p}


variable {S : PolyMatrix} {W : GermTable p}


open Matrix
variable {A B : RealTable} {x y : RealRow} {n : ℕ}
    {U : Set Labels}


lemma trace_square (A B : RealTable) :
    ((B*A-A*B)*(A*A)).trace = 0 := by
  rw [sub_mul,trace_sub,sub_eq_zero,Matrix.mul_assoc,← Matrix.mul_assoc B,
    Matrix.mul_assoc A B,trace_mul_comm A]
  simp only [Matrix.mul_assoc]

lemma trace_both (A B : RealTable) :
    ((B*A-A*B)*(A*B+B*A)).trace = 0 := by
  have hp : (B*A*(A*B)).trace = (A*B*(B*A)).trace := trace_mul_comm _ _
  have hq : (B*A*(B*A)).trace = (A*B*(A*B)).trace := by
    rw [Matrix.mul_assoc B A,trace_mul_comm B]
    simp only [Matrix.mul_assoc]
  rw [sub_mul,trace_sub,mul_add,mul_add,trace_add,trace_add,hp,hq]
  ring

lemma trace_one_row (M N : RealTable)
    (h : ∀ i : Fin 4, i ≠ 3 → M i = 0)
    (h₁ : M 3 1 = 0) (h₂ : M 3 2 = 0) (h₃ : M 3 3 = 0) :
    (M*N).trace = M 3 0 * N 0 3 := by
  have hh : M 0 = 0 := h _ (by decide)
  have hk : M 1 = 0 := h _ (by decide)
  have hl : M 2 = 0 := h _ (by decide)
  simp [trace,Fin.sum_univ_four,Matrix.mul_apply,hh,hk,hl,h₁,h₂,h₃]

theorem commute (h : ∀ i : Fin 4, i ≠ 3 → (B*A-A*B) i = 0)
    (he : (B*A-A*B) 3 1 = 0 ∧ (B*A-A*B) 3 2 = 0)
    (hn : (A*A) 0 3 ≠ 0 ∨ (A*B) 0 3 ≠ 0) : A * B = B * A := by
  let M := B*A-A*B
  have ht : M.trace = 0 := by unfold M;rw [trace_sub,trace_mul_comm,sub_self]
  have h₀ : M 0 = 0 := h _ (by decide)
  have h₁ : M 1 = 0 := h _ (by decide)
  have h₂ : M 2 = 0 := h _ (by decide)
  have h₃ : M 3 3 = 0 := by simpa only [trace,Fin.sum_univ_four,diag_apply,h₀,h₁,h₂,
    Pi.zero_apply,zero_add] using ht
  have hw : M 3 0 = 0 := by
    have eq := fun N => trace_one_row M N h he.1 he.2 h₃
    rcases hn with hn|hn
    · exact (mul_eq_zero.mp ((eq _).symm.trans (trace_square A B))).resolve_right hn
    have hi : (B*A) 0 3 = (A*B) 0 3 := sub_eq_zero.mp (congrFun h₀ 3)
    have hw := (eq _).symm.trans (trace_both A B)
    rw [Matrix.add_apply,hi] at hw
    exact (mul_eq_zero.mp hw).resolve_right (by exact fun hz => hn (by linarith))
  refine (sub_eq_zero.mp (show M = 0 from ?_)).symm
  apply Matrix.ext
  intro i j
  by_cases hi : i = 3
  · subst i
    fin_cases j <;> first | exact hw | exact he.1 | exact he.2 | exact h₃
  exact congrFun (h i hi) j

end Field
end Spectral
end Heat.Flows
