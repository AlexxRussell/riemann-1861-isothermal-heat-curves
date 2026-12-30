module

public import Heat.Helmholtz.RecoveryQuadratic

@[expose] public section

/-! The highest-order Laplace symbol of a pulled-back row is contraction with the full Gram matrix. -/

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

variable {F G K L : Rows p}


lemma same (h : f-g ∈ I) : modI I f = modI I g := by
  apply sub_eq_zero.mp
  rw [←map_sub]
  exact zero_of_mem h

lemma same_mem (h : modI I f = modI I g) : f-g ∈ I :=
  mem_of_zero (by rw [map_sub,h,sub_self])

lemma Top.trace_axis (h : Top I (n+2) a b F) (l : Fin 3) :
    modI (jet I (n+1)) (Line.grad (Line.grad (F 0 0) l) l) =
      modI (jet I (n+1)) (F 2 0*(Line.grad a l * Line.grad a l) +
        2*F 1 1*(Line.grad a l * Line.grad b l) + F 0 2*(Line.grad b l * Line.grad b l)) := by
  have hz := lower_grad (h.chain 0 0 (n+2) (by omega) l) l
  rw [grad_sub,Pi.sub_apply] at hz
  have h₀ := same hz
  have h₁ := same (h.chain 1 0 (n+1) (by omega) l)
  have h₂ := same (h.chain 0 1 (n+1) (by omega) l)
  have h₃ := zero_of_mem (h.depth 1 0 (n+1) (by omega))
  have h₄ := zero_of_mem (h.depth 0 1 (n+1) (by omega))
  simp only [Nat.reduceAdd] at h₁ h₂
  simp only [grad_add,grad_mul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Nat.reduceAdd,
    map_add,map_mul,map_ofNat,h₁,h₂,h₃,h₄] at h₀ ⊢
  linear_combination h₀

lemma trace_sum (f : germs p) : Line.lap f = ∑ i, Line.grad (Line.grad f i) i := by
  rw [Fin.sum_univ_three]
  rfl

lemma Top.trace (h : Top I (n+2) a b F) :
    modI (jet I (n+1)) (Line.lap (F 0 0)) =
      modI (jet I (n+1)) (contract (Line.grad a ⬝ᵥ Line.grad a)
        (Line.grad a ⬝ᵥ Line.grad b) (Line.grad b ⬝ᵥ Line.grad b) F 0 0) := by
  rw [trace_sum,map_sum]
  simp only [h.trace_axis,←map_sum,Finset.sum_add_distrib,←Finset.mul_sum]
  rw [contract_at,dotProduct,dotProduct,dotProduct]
  congr 1
  ring

lemma Frame.contract_zero (hr : Frame (Line.grad a) (Line.grad b) c d u v t)
    (hf : Top I (n+4) a b F) (hg : Top I (n+4) a b G)
    (he : Line.lap (F 0 0 + t * G 0 0) ∈ jet I (n+3)) :
    quad c d u v t F G 0 0 ∈ jet I (n+3) := by
  have ht := (Top.trace (n := n+2) (hf.add (hg.smul t)))
  rw [hr.first,hr.mixed,hr.last] at ht
  rw [quad_eq]
  apply mem_of_zero
  rw [←ht]
  exact zero_of_mem he

end Heat.Helmholtz.Recovery
