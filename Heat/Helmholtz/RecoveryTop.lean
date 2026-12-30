module

public import Heat.Helmholtz.RecoveryExtract

@[expose] public section

/-! Leading homogeneous families are closed under multiplication by arbitrary spatial coefficients. -/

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


structure Top (I : Ideal (germs p)) (n : ℕ) (a b : germs p) (F : Rows p) : Prop where
  chain : Chain I (n+1) a b F
  coeff : Coeff I n F

namespace Top

lemma depth (h : Top I n a b F) : Depth I n F :=
  (h.chain.le (by omega)).depth h.coeff

lemma add (h : Top I n a b F) (k : Top I n a b G) : Top I n a b (F+G) := by
  refine ⟨?_,fun i j hij => I.add_mem (h.coeff i j hij) (k.coeff i j hij)⟩
  intro i j m hm l
  have he := (jet I m).add_mem (h.chain i j m hm l) (k.chain i j m hm l)
  simp only [Pi.add_apply,grad_add]
  convert he using 1
  ring

lemma smul (h : Top I n a b F) (u : germs p) : Top I n a b (u • F) := by
  refine ⟨?_,fun i j hij => I.mul_mem_left _ (h.coeff i j hij)⟩
  intro i j m hm l
  have he := (jet I m).add_mem ((jet I m).mul_mem_left u (h.chain i j m hm l))
    ((jet I m).mul_mem_left (Line.grad u l) (h.depth i j m (by omega)))
  simp only [Pi.smul_apply,smul_eq_mul,grad_mul,Pi.add_apply]
  convert he using 1
  ring

end Top

def shift (i j : ℕ) (F : Rows p) : Rows p := fun k l => F (k+i) (l+j)

lemma Top.shifted {i j : ℕ} (h : Top I (n+(i+j)) a b F) :
    Top I n a b (shift i j F) := by
  refine ⟨?_,fun k l hk => h.coeff (k+i) (l+j) (by omega)⟩
  intro k l m hm t
  simpa only [shift,Nat.add_right_comm _ 1] using
    h.chain (k+i) (l+j) m (by omega) t

def contract (c d t : germs p) (F : Rows p) : Rows p :=
  c • shift 2 0 F + (2*d) • shift 1 1 F + t • shift 0 2 F

lemma contract_at (c d t : germs p) (F : Rows p) (i j : ℕ) :
    contract c d t F i j = c * F (i+2) j + 2*d * F (i+1) (j+1) + t * F i (j+2) := rfl

lemma Top.contracts (h : Top I (n+2) a b F) (c d t : germs p) :
    Top I n a b (contract c d t F) :=
  (((Top.shifted (i := 2) (j := 0) h).smul c).add
    ((Top.shifted (i := 1) (j := 1) h).smul (2*d))).add
      ((Top.shifted (i := 0) (j := 2) h).smul t)

end Heat.Helmholtz.Recovery
