module

public import Heat.Helmholtz.WideWaveMark

@[expose] public section

/-! The order-four row and its shift have a common cubic, with determinant the sixth tangent power times a cubic. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace WideWave
open Null (germs)
open Line (evaluate vanish)
open Conic (RingC form_add form_zero form_C form_X deg_mul)
open Module (finrank)
open Polynomial
open scoped Polynomial
variable {p : Point} {P Q K : RingC} {u v : germs p} {n : ℕ}
open scoped Line
open Null (diff)
open Conic (coord coord_degree)
variable {F G a b : germs p} {V W : Fin 3 → germs p}
variable {X Y Z T : Coef}

lemma mark_bound (V W : Fin 3 → germs p) :
    (coded V^3*coded W).fst.natDegree ≤ 8 ∧ (coded V^3*coded W).snd.natDegree ≤ 10 := by
  let U := coded V
  let L := coded W
  have hu : U.fst.natDegree ≤ 2 := by rw [show U = coded V from rfl,coded_fst]; exact linear_bound V
  have hl : L.fst.natDegree ≤ 2 := by rw [show L = coded W from rfl,coded_fst]; exact linear_bound W
  have h₂ : (U*U).fst.natDegree ≤ 4 := deg_mul hu hu
  have h₃ : (U*U*U).fst.natDegree ≤ 6 := deg_mul h₂ hu
  have hs : (U*U).snd.natDegree ≤ 6 := by
    rw [snd_times]
    exact natDegree_add_le_of_degree_le (deg_mul hu (coded_bound V)) (deg_mul (coded_bound V) hu)
  have ht : (U*U*U).snd.natDegree ≤ 8 := by
    rw [snd_times]
    exact natDegree_add_le_of_degree_le (deg_mul h₂ (coded_bound V)) (deg_mul hs hu)
  rw [pow_succ,pow_two,snd_times]
  exact ⟨deg_mul h₃ hl,natDegree_add_le_of_degree_le (deg_mul h₃ (coded_bound W)) (deg_mul ht hl)⟩

def matrix (V A B : Fin 3 → germs p) : Rows :=
  ⟨(coded V^3*coded A).fst,(coded V^3*coded B).fst,
    (coded V^3*coded A).snd,(coded V^3*coded B).snd,
    (mark_bound V A).1,(mark_bound V B).1,(mark_bound V A).2,(mark_bound V B).2⟩

def cubic (A B : Fin 3 → germs p) :=
  (coded A).fst * (coded B).snd - (coded B).fst * (coded A).snd

lemma cubic_bound (A B : Fin 3 → germs p) : (cubic A B).natDegree ≤ 6 := by
  rw [cubic,coded_fst,coded_fst]
  exact (natDegree_sub_le _ _).trans (max_le (deg_mul (linear_bound A) (coded_bound B))
    (deg_mul (linear_bound B) (coded_bound A)))

lemma matrix_det (V A B : Fin 3 → germs p) :
    det (matrix V A B) = (linear V)^6 * cubic A B := by
  simp only [matrix,det,cubic,pow_succ,pow_zero,one_mul,fst_times,snd_times,coded_fst]
  ring

end WideWave

end Heat.Helmholtz.Rational
