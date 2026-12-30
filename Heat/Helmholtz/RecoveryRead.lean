module

public import Heat.Helmholtz.RecoveryCube

@[expose] public section

/-! Read off the spatial and traced parts of the linearized Gram equations. -/

noncomputable section
namespace Heat.Helmholtz.Recovery
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm
  zero_iff eq_iff)
open Line (evaluate evaluate_at grad grad_at pack cross_pack dot_pack vanish zero_jet diff_zero
  diff_sum grad_sub lap_diff)
open Umbilic (Vec walk walk_zero walk_add walk_sub walk_mul walk_const grad_mul grad_add
  H H_symm speed)

variable {p : Point} {I : Ideal (germs p)} {a b c d f g h u v t : germs p}
  {A B V : Vec p} {m n k : ℕ}

def linear (A : Vec p) (T : Cube) (i j : Fin 3) := ∑ k, evaluate p (A k) * T i j k

def traced (A : Vec p) (T : Cube) (i : Fin 3) :=
  ∑ k, ∑ j, evaluate p (Line.grad (A k) j) * T i j k

lemma Start.read (h : Start V n f) (A : Vec p) (i j : Fin 3) :
    level V n (Line.grad (Line.grad (walk A f) j) i) = linear A (cube V n f) i j := by
  simp only [walk,dotProduct,grad_sum,map_sum,linear]
  apply Finset.sum_congr rfl
  intro k _
  have hh := lower_grad h.ordinary k
  have ht := lower_grad (lower_grad (lower_grad h.previous k) j) i
  rw [grad_mul,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
    grad_add,Pi.add_apply,map_add,
    level_eq (lower_grad ((jet _ _).mul_mem_right (Line.grad (A k) j) hh) i),
    zero_add,start_grad i (lower_grad hh j) ht]
  rfl

lemma Start.read_part (h : Start V n f) (u : germs p) (i k : Fin 3) :
    level V n (Line.grad (Line.lap (u * Line.grad f k)) i) =
    2 * ∑ j, evaluate p (Line.grad u j) * cube V n f i j k := by
  have hd : Line.lap (Line.grad f k) ∈ jet (strand V n) 1 := by
    rw [Line.grad,lap_diff]
    exact lower h.source _
  have hh := lower_grad h.ordinary k
  have ht := (jet (strand V n) 1).add_mem ((jet _ _).mul_mem_left u hd)
    ((jet _ _).mul_mem_left (Line.lap u) hh)
  rw [lap_mul,two_mul,grad_add,Pi.add_apply,map_add,level_eq (lower_grad ht i),
    zero_add,grad_add,Pi.add_apply,map_add,two_mul]
  congr 1
  all_goals
    rw [dotProduct,grad_sum,map_sum]
    exact Finset.sum_congr rfl fun j _ => start_grad i (lower_grad hh j)
      (lower_grad (lower_grad (lower_grad h.previous k) j) i) _

lemma Start.read_lap (h : Start V n f) (A : Vec p) (i : Fin 3) :
    level V n (Line.grad (Line.lap (walk A f)) i) = 2 * traced A (cube V n f) i := by
  rw [walk,dotProduct,Line.lap_sum,grad_sum,map_sum,traced,Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => h.read_part _ i k

end Heat.Helmholtz.Recovery
