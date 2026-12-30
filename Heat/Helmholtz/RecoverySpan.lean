module

public import Heat.Helmholtz.RecoveryRank

@[expose] public section

/-! Recover all Cartesian Hessian entries from their three horizontal contractions and stability along the vertical. -/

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


lemma cancel {x y : germs p} (hx : IsUnit x) (h : x*y ∈ I) : y ∈ I := by
  obtain ⟨z,hz⟩ := hx.exists_left_inv
  have he := I.mul_mem_left z h
  rwa [←mul_assoc,hz,one_mul] at he

lemma span_mem {X : Vec p} (hn : IsUnit ((A ⨯₃ B) ⬝ᵥ (A ⨯₃ B)))
    (ha : X ⬝ᵥ A ∈ I) (hb : X ⬝ᵥ B ∈ I) (ht : X ⬝ᵥ (A ⨯₃ B) ∈ I) (Y : Vec p) :
    X ⬝ᵥ Y ∈ I := by
  apply cancel hn
  rw [metric_formula,dotProduct_comm A X,dotProduct_comm B X,dotProduct_comm _ X]
  exact I.add_mem (I.sub_mem (I.add_mem (I.mul_mem_right _ ht)
    (I.mul_mem_right _ (I.mul_mem_left _ ha)))
    (I.mul_mem_left _ (I.add_mem (I.mul_mem_right _ ha) (I.mul_mem_right _ hb))))
    (I.mul_mem_right _ (I.mul_mem_left _ hb))

lemma H_span {X : Vec p} (hn : IsUnit ((A ⨯₃ B) ⬝ᵥ (A ⨯₃ B)))
    (ha : H f X A ∈ I) (hb : H f X B ∈ I) (ht : H f X (A ⨯₃ B) ∈ I) (Y : Vec p) :
    H f X Y ∈ I := span_mem hn ha hb ht Y

lemma Stable.fills (hs : Stable I (A ⨯₃ B)) (hf : f ∈ jet I 1)
    (hn : IsUnit ((A ⨯₃ B) ⬝ᵥ (A ⨯₃ B)))
    (ha : H f A A ∈ I) (hb : H f A B ∈ I) (hc : H f B B ∈ I) :
    f ∈ jet I 2 := by
  have full (X Y : Vec p) : H f X Y ∈ I := by
    apply H_span hn
    · rw [H_symm f X]
      exact H_span hn ha hb (by rw [H_symm]; exact hs.vertical hf A) X
    · rw [H_symm f X]
      exact H_span hn (by rw [H_symm]; exact hb) hc (by rw [H_symm]; exact hs.vertical hf B) X
    rw [H_symm f X]
    exact hs.vertical hf X
  apply raise hf
  intro i
  apply raise (lower_grad hf i)
  intro j
  have hh := full (axisG p j) (axisG p i)
  rw [H,axis_dot,Umbilic.transport,walk,axisG,single_one_dotProduct] at hh
  exact hh

end Heat.Helmholtz.Recovery
