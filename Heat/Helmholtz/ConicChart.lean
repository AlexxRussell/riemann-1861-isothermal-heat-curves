module

public import Heat.Helmholtz.ConicForm

@[expose] public section

/-! Multiplication by a null-coordinate polynomial is adjoint to real directional differentiation. -/

noncomputable section
namespace Heat.Helmholtz.Conic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line


open Polynomial
open scoped Polynomial


variable {p : Point} {d i : ℕ} {f : germs p} {P : RingC}

def coord : Fin 3 → RingC :=
  ![C (1/2) * (1-Polynomial.X^2), C (Complex.I/2) * (1+Polynomial.X^2), Polynomial.X]

lemma symbol_X (hf : TraceFree d f) (j : Fin 3) (hi : i ≤ 2*d) :
    form (d+1) f (Polynomial.X^i * coord j) = moment d (diff (axis j) f) i := by
  fin_cases j
  · change form (d+1) f (Polynomial.X^i * (C (1/2) * (1-Polynomial.X^2))) = moment d (dx f) i
    rw [mul_left_comm,form_C,mul_sub,mul_one,← pow_add,map_sub,form_X,form_X,moment_x _ hi]
    ring
  · change form (d+1) f (Polynomial.X^i * (C (Complex.I/2) * (1+Polynomial.X^2))) = moment d (dy f) i
    rw [mul_left_comm,form_C,mul_add,mul_one,← pow_add,map_add,form_X,form_X,moment_y _ hi]
    ring
  change form (d+1) f (Polynomial.X^i * Polynomial.X) = moment d (dz f) i
  rw [← pow_succ,form_X,move₁ hf hi]

theorem symbol (hf : TraceFree d f) (j : Fin 3) (hp : P.natDegree ≤ 2*d) :
    form (d+1) f (P * coord j) = form d (diff (axis j) f) P := by
  rw [← P.sum_C_mul_X_pow_eq,Polynomial.sum_def,Finset.sum_mul,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [mul_assoc,form_C,form_C,form_X,symbol_X hf j ((le_natDegree_of_mem_supp i hi).trans hp)]

end Heat.Helmholtz.Conic
