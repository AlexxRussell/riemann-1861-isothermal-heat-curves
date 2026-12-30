module

public import Heat.Helmholtz.RecoveryProlong

@[expose] public section

/-! A binary family lists the pulled-back label derivatives of one analytic function. Rowwise contact is measured on a triangular set of indices. -/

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


abbrev Rows (p : Point) := ℕ → ℕ → germs p

variable {F G : Rows p}

def Tracks (a b : germs p) (F : Rows p) :=
  ∀ i j l, Line.grad (F i j) l =
    F (i+1) j * Line.grad a l + F i (j+1) * Line.grad b l

def Chain (I : Ideal (germs p)) (n : ℕ) (a b : germs p) (F : Rows p) :=
  ∀ i j k, i+j+k+1 ≤ n → ∀ l,
    Line.grad (F i j) l - (F (i+1) j * Line.grad a l + F i (j+1) * Line.grad b l) ∈ jet I k

def Coeff (I : Ideal (germs p)) (n : ℕ) (F : Rows p) :=
  ∀ i j, i+j ≤ n → F i j ∈ I

def Depth (I : Ideal (germs p)) (n : ℕ) (F : Rows p) :=
  ∀ i j k, i+j+k ≤ n → F i j ∈ jet I k

lemma Tracks.walk (h : Tracks a b F) (X : Vec p) (i j : ℕ) :
    Umbilic.walk X (F i j) = F (i+1) j * Umbilic.walk X a + F i (j+1) * Umbilic.walk X b := by
  unfold Umbilic.walk
  simp only [dotProduct,h i j,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma Tracks.compare (h : Tracks a b F) (h' : Tracks c d G)
    (ha : c-a ∈ jet I n) (hb : d-b ∈ jet I n) : Chain I n a b (G-F) := by
  intro i j k hk l
  have ha' := lower_grad (small ha (by omega : k+1 ≤ n)) l
  have hb' := lower_grad (small hb (by omega : k+1 ≤ n)) l
  have he := (jet I k).add_mem ((jet I k).mul_mem_left (G (i+1) j) ha')
    ((jet I k).mul_mem_left (G i (j+1)) hb')
  simp only [Pi.sub_apply,grad_sub,h i j,h' i j]
  simp only [grad_sub,Pi.sub_apply] at he
  convert he using 1
  ring

lemma Chain.depth (h : Chain I n a b F) (he : Coeff I n F) : Depth I n F := by
  intro i j k hk
  induction k generalizing i j with
  | zero => exact he i j (by omega)
  | succ k ih =>
    apply raise (ih i j (by omega))
    intro l
    have ht := (jet I k).add_mem ((jet I k).mul_mem_right (Line.grad a l)
      (ih (i+1) j (by omega))) ((jet I k).mul_mem_right (Line.grad b l)
      (ih i (j+1) (by omega)))
    simpa only [sub_add_cancel] using (jet I k).add_mem (h i j k (by omega) l) ht

end Heat.Helmholtz.Recovery
