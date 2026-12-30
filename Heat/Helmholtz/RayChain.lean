module

public import Heat.Helmholtz.RayVertical

@[expose] public section

/-! Commute spatial differentiation through the Invertible.fibre derivative by tracking the change in tangent vector. -/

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



structure VerticalChain (s : I → Batch p) (u : J → Batch p) (x : Ω) (v : J → ℝ)
    (A : Fin 3 → Batch p) (U : Fin 3 → germs (p x)) (n : ℕ)
    (f : Batch p) (F : germs (p x)) : Prop where
  fixed : Steady s u x v n f
  move : Sense s u x v n (walk A f) (F + Invertible.fibre U (f x))

lemma walk_diff (A : Fin 3 → Batch p) (f : Batch p) (i : Fin 3) :
    d i (walk A f) = walk (fun j => d i (A j)) f + walk A (d i f) := by
  simp only [walk,vector,dotProduct,d_sum,d_mul,Finset.sum_add_distrib,d_comm i]

lemma fibre_diff {o : Point} (V : Fin 3 → germs o) (F : germs o) (i : Fin 3) :
    Line.grad (Invertible.fibre V F) i = Invertible.fibre (fun j => Line.grad (V j) i) F + Invertible.fibre V (Line.grad F i) := by
  simp only [Invertible.fibre,Line.grad,dotProduct,diff_sum,diff_mul,Finset.sum_add_distrib,Null.comm (axis i)]

lemma VerticalChain.grad (h : VerticalChain s u x v A U (n+2) f F)
    (ha : ∀ i, Sense s u x v (n+2) (A i) (U i)) (i : Fin 3) :
    VerticalChain s u x v A U (n+1) (d i f) (Line.grad F i) := by
  refine ⟨h.fixed.grad i,?_⟩
  have hj (j : Fin 3) : Sense s u x v (n+1) (vector f j) ((0 : Fin 3 → germs (p x)) j) :=
    h.fixed.grad j
  have he := (h.move.grad i).sub (sense_dot (fun j => (ha j).grad i) hj)
  rw [walk_diff,show walk (fun j => d i (A j)) f = (fun j => d i (A j)) ⬝ᵥ vector f from rfl,
    add_sub_cancel_left,Umbilic.grad_add,Pi.add_apply,fibre_diff,
    dotProduct_zero,add_zero] at he
  convert he using 1
  change Line.grad F i + Invertible.fibre U (Line.grad (f x) i) =
    Line.grad F i + (Invertible.fibre (fun j => Line.grad (U j) i) (f x) + Invertible.fibre U (Line.grad (f x) i)) -
      Invertible.fibre (fun j => Line.grad (U j) i) (f x)
  abel

lemma VerticalChain.finish (h : VerticalChain s u x v A U n f F)
    (hu : ∀ i, U i ∈ vanish (p x) n) : Vertical s u x v A n f F := by
  refine ⟨h.fixed,h.move.change ?_⟩
  rw [add_sub_cancel_left]
  unfold Invertible.fibre dotProduct
  apply (vanish _ _).sum_mem
  exact fun i _ => (vanish _ _).mul_mem_right _ (hu i)

end Ray

end Heat.Helmholtz.Rational
