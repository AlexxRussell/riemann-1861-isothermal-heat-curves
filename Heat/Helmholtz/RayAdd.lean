module

public import Heat.Helmholtz.RayGraded

@[expose] public section

/-! Additivity at every level of the reduced tower. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Ray
open Null (germs)
open Line (evaluate vanish)
variable {Ω I J : Type*} [Fintype J] {p : Ω → Point} {s : I → Batch p} {u : J → Batch p}
  {x : Ω} {v : J → ℝ} {f g : Batch p} {F G : germs (p x)} {n m : ℕ}

lemma lap_zero (p : Ω → Point) : lap (0 : Batch p) = 0 := by
  simp [lap_sum,d_zero]

lemma trace_zero (o : Point) : Line.lap (0 : germs o) = 0 := by
  simp [Line.lap,Line.diff_zero]

lemma lap_sub (f g : Batch p) : lap (f-g) = lap f-lap g :=
  funext fun _ => Recovery.lap_sub _ _

lemma Graded.zero : Graded s u x v m n 0 0 := by
  induction m generalizing n with
  | zero => exact Sense.zero
  | succ m ih => exact ⟨Sense.zero,by rw [lap_zero,trace_zero];exact ih⟩

lemma Graded.add (h : Graded s u x v m n f F) (k : Graded s u x v m n g G) :
    Graded s u x v m n (f+g) (F+G) := by
  induction m generalizing n f g F G with
  | zero => exact h.now.add k.now
  | succ m ih =>
    exact ⟨h.now.add k.now,by rw [lap_add,Line.lap_add];exact ih h.2 k.2⟩

lemma Graded.sub (h : Graded s u x v m n f F) (k : Graded s u x v m n g G) :
    Graded s u x v m n (f-g) (F-G) := by
  induction m generalizing n f g F G with
  | zero => exact h.now.sub k.now
  | succ m ih =>
    exact ⟨h.now.sub k.now,by rw [lap_sub,Recovery.lap_sub];exact ih h.2 k.2⟩

lemma Graded.sum {K : Type*} [Fintype K] {f : K → Batch p} {F : K → germs (p x)}
    (h : ∀ i, Graded s u x v m n (f i) (F i)) :
    Graded s u x v m n (∑ i,f i) (∑ i,F i) := by
  classical
  generalize (Finset.univ : Finset K) = T
  induction T using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty];exact Graded.zero
  | @insert i T hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi];exact (h i).add ih

end Ray

end Heat.Helmholtz.Rational
