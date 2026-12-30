module

public import Heat.Helmholtz.RecoveryTrace

@[expose] public section

/-! The Laplace equation gives one more order of contact in traced derivatives. -/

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

lemma lap_sub (f g : germs p) : Line.lap (f-g) = Line.lap f - Line.lap g := by
  simp only [Line.lap,diff_sub]
  ring

lemma lap_mul (f g : germs p) : Line.lap (f*g) = f * Line.lap g +
    Line.lap f * g + 2 * (Line.grad f ⬝ᵥ Line.grad g) := by
  simp only [Line.lap,Line.grad,diff_mul,diff_add,dotProduct,Fin.sum_univ_three]
  ring

structure High (I : Ideal (germs p)) (n : ℕ) (f : germs p) : Prop where
  ordinary : f ∈ jet I (n+1)
  trace : Line.lap f ∈ jet I n

namespace High

lemma add (hf : High I n f) (hg : High I n g) : High I n (f+g) :=
  ⟨(jet I _).add_mem hf.ordinary hg.ordinary, by
    rw [Line.lap_add]
    exact (jet I _).add_mem hf.trace hg.trace⟩

lemma sub (hf : High I n f) (hg : High I n g) : High I n (f-g) :=
  ⟨(jet I _).sub_mem hf.ordinary hg.ordinary, by
    rw [lap_sub]
    exact (jet I _).sub_mem hf.trace hg.trace⟩

lemma mul (hf : High I n f) (g : germs p) : High I n (g*f) := by
  refine ⟨(jet I _).mul_mem_left _ hf.ordinary, ?_⟩
  rw [lap_mul]
  exact (jet I _).add_mem ((jet I _).add_mem ((jet I _).mul_mem_left _ hf.trace)
    ((jet I _).mul_mem_left _ (down hf.ordinary)))
    ((jet I _).mul_mem_left _ (dot_mem _ (lower_grad hf.ordinary)))

lemma axis (hf : High I (n+1) f) (i : Fin 3) : High I n (Line.grad f i) := by
  refine ⟨lower_grad hf.ordinary i, ?_⟩
  rw [Line.grad,lap_diff]
  exact lower hf.trace _

lemma dot (hf : High I (n+1) f) (A : Vec p) : High I n (A ⬝ᵥ Line.grad f) := by
  rw [dotProduct,Fin.sum_univ_three]
  exact (((hf.axis _).mul _).add ((hf.axis _).mul _)).add ((hf.axis _).mul _)

lemma gram (hf : High I (n+1) (f-a)) (hg : High I (n+1) (g-b)) :
    High I n (Line.grad f ⬝ᵥ Line.grad g - Line.grad a ⬝ᵥ Line.grad b) := by
  have ht := (hf.dot (Line.grad g)).add (hg.dot (Line.grad a))
  rw [grad_sub,grad_sub,dotProduct_sub,dotProduct_sub,dotProduct_comm (Line.grad g),
    dotProduct_comm (Line.grad g),sub_add_sub_cancel] at ht
  exact ht

end High

end Heat.Helmholtz.Recovery
