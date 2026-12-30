module

public import Heat.Helmholtz.RecoveryCubic

@[expose] public section

/-! At binary degree five the full polarized Gram system has trivial homogeneous kernel. -/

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


lemma contract_comm (c d t u v b : germs p) (F : Rows p) :
    contract c d t (contract u v b F) = contract u v b (contract c d t F) := by
  funext i j
  simp only [contract_at]
  ring

lemma contract_add (c d t : germs p) (F G : Rows p) :
    contract c d t (F+G) = contract c d t F + contract c d t G := by
  funext i j
  simp only [contract_at,Pi.add_apply]
  ring

lemma Coeff.contracts (h : Coeff I (n+2) F) (c d t : germs p) :
    Coeff I n (contract c d t F) := by
  intro i j hij
  rw [contract_at]
  exact I.add_mem (I.add_mem (I.mul_mem_left _ (h _ _ (by omega)))
    (I.mul_mem_left _ (h _ _ (by omega)))) (I.mul_mem_left _ (h _ _ (by omega)))

lemma Coeff.right (h : Coeff I n (F+G)) (hf : Coeff I n F) : Coeff I n G := by
  intro i j hij
  simpa only [Pi.add_apply,add_sub_cancel_left] using I.sub_mem (h i j hij) (hf i j hij)

lemma Coeff.left (h : Coeff I n (F+G)) (hg : Coeff I n G) : Coeff I n F := by
  rw [add_comm] at h
  exact h.right hg

theorem koszul (h : IsUnit (c^2-4*c*d*v+4*d^2*u))
    (hf : Coeff I 4 F) (hg : Coeff I 4 G)
    (hc : Coeff I (n+3) (contract c d 0 F))
    (hm : Coeff I (n+3) (contract u v 1 F + contract c d 0 G))
    (hd : Coeff I (n+3) (contract u v 1 G)) :
    Coeff I (n+5) F ∧ Coeff I (n+5) G := by
  have h₁ := hc.contracts u v 1
  have h₂ := hm.contracts u v 1
  rw [contract_comm] at h₁
  rw [contract_add,contract_comm u v 1 c d 0] at h₂
  have hw := cubic h (hf.contracts u v 1) h₁ (h₂.left (hd.contracts c d 0))
  exact ⟨cubic h (hf.le (by decide)) hc hw,cubic h (hg.le (by decide)) (hm.right hw) hd⟩

end Heat.Helmholtz.Recovery
