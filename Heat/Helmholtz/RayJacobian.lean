module

public import Heat.Helmholtz.RayResponse

@[expose] public section

/-! Differentiate the Jacobian constraint in the probe direction at every Laplacian level. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Ray
open Null (germs)
open Line (evaluate vanish)
variable {Ω I J : Type*} [Fintype J] {p : Ω → Point} {s : I → Batch p} {u : J → Batch p}
  {x : Ω} {v : J → ℝ} {f g : Batch p} {F G : germs (p x)} {n m : ℕ}

open Null (diff diff_add diff_mul)
open scoped Line
open Line (smul_diff diff_sum)
open Wave (delta delta_diff delta_zero)

variable {A B : Fin 3 → Batch p} {U V : Fin 3 → germs (p x)}

def readVec (A : Fin 3 → Batch p) (x : Ω) (i : Fin 3) := A i x

lemma grade_dot (h : ∀ i, Graded s u x v m n (A i) (U i))
    (k : ∀ i, Graded s u x v m n (B i) (V i)) (hm : m < n) :
    Graded s u x v m n (A ⬝ᵥ B) (U ⬝ᵥ readVec B x + readVec A x ⬝ᵥ V) := by
  simp only [dotProduct,←Finset.sum_add_distrib]
  exact Graded.sum fun i => (h i).prod (k i) hm

lemma grade_cross (h : ∀ i, Graded s u x v m n (A i) (U i))
    (k : ∀ i, Graded s u x v m n (B i) (V i)) (hm : m < n) (i : Fin 3) :
    Graded s u x v m n ((A ⨯₃ B) i) ((U ⨯₃ readVec B x + readVec A x ⨯₃ V) i) := by
  have ht (j l : Fin 3) :
      Graded s u x v m n (A j*B l - A l*B j)
        ((U j*B l x - U l*B j x) + (A j x*V l - A l x*V j)) := by
    convert ((h j).prod (k l) hm).sub ((h l).prod (k j) hm) using 1
    ring
  fin_cases i
  · exact ht 1 2
  · exact ht 2 0
  exact ht 0 1

def jacobian (A : Fin 3 → Batch p) : Batch p :=
  vector (A 2) ⬝ᵥ (vector (A 0) ⨯₃ vector (A 1))

lemma jacobian_at (A : Fin 3 → Batch p) (x : Ω) :
    jacobian A x = Conic.jac (readVec A x) := by
  simp only [jacobian,Conic.jac,dotProduct,Fin.sum_univ_three,readVec,vector,d,cross_apply,Pi.add_apply,Pi.sub_apply,
    Pi.mul_apply,Matrix.cons_val]

lemma jacobian_grade (h : ∀ i, Graded s u x v m (n+1) (A i) (U i)) (hm : m < n) :
    Graded s u x v m n (jacobian A)
      (Line.terms (Conic.adj (readVec A x)) (Line.expand U)) := by
  have h₁ (i) (j) : Graded s u x v m n (vector (A i) j) (Line.grad (U i) j) :=
    (h i).grad hm.le j
  unfold jacobian
  convert grade_dot (h₁ 2) (grade_cross (h₁ 0) (h₁ 1) hm) hm using 1
  rw [Conic.adj_terms]
  simp only [dotProduct,Fin.sum_univ_three,readVec,vector,d,cross_apply,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,
    Matrix.cons_val]
  ring

end Ray

end Heat.Helmholtz.Rational
