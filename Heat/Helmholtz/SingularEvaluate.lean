module

public import Heat.Helmholtz.SingularSelection

@[expose] public section

/-! The pointwise tensor tests are exactly the values of the corresponding identities of germs. -/

noncomputable section
namespace Heat.Helmholtz.Singular
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

open Null (germs diff diff_add diff_sub diff_mul diff_const diff_neg)
open Line (evaluate grad_sub)
open Umbilic (Vec walk H speed H_symm grad_add grad_mul walk_zero walk_const
    walk_add walk_sub walk_mul walk_dot transport_add transport_sub transport_smul)
local notation "D" => Umbilic.transport
open Recovery (Model Law System Spatial Agreement Cube Harmonic Kernel metric_formula cube
    strand prior level level_eq lower_grad down same same_mem modI)

variable {p : Point} {I : Ideal (germs p)} {X Y : Model p} {M : Law}
  {N A B U V W : Vec p} {a b c d f g t u v w : germs p}
  {n : ℕ} {i : Fin 3} {r s : ℝ} {R S : Cube}
  {ρ τ m l h z : germs p} {q : Point} {κ : ℝ}

lemma bil_sub (L K : Form) (A B : Point) : bil (L-K) A B = bil L A B - bil K A B := by
  simp only [bil_sum,Pi.sub_apply,sub_mul,mul_sub,Finset.sum_sub_distrib]

lemma bil_smul (L : Form) (v : ℝ) (A B : Point) :
    bil (v • L) A B = v * bil L A B := by
  simp only [bil_sum,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc,mul_left_comm v]

lemma bil_outer (X Y A B : Point) :
    bil (outer X Y) A B = (A ⬝ᵥ X)*(B ⬝ᵥ Y) := by
  rw [dotProduct_comm B Y]
  simp only [bil,outer,smul_dotProduct,smul_eq_mul]
  simp only [dotProduct,Finset.sum_mul,mul_assoc]

lemma eval_H (f : germs p) (A B : Vec p) :
    evaluate p (H f A B) = bil (derivative (Line.grad f)) (seed A) (seed B) := by
  simp only [H_eq,bil_sum,map_sum,map_mul,derivative,seed]

lemma eval_first (X : Model p) (A B : Vec p) :
    evaluate p (principal X A B) = bil (first X) (seed A) (seed B) := by
  rw [principal_apply,map_sub,map_mul,eval_H,eval_H,first,bil_sub,bil_smul]
  rfl

lemma eval_last (X : Model p) (A B : Vec p) :
    evaluate p (corrected X A B) = bil (last X) (seed A) (seed B) := by
  rw [corrected,map_sub,map_mul,map_mul,map_ofNat,eval_first,last,bil_sub,bil_smul,bil_outer,
    walk,walk,seed_dot,seed_dot]
  ring

def Evaluated (X : Model p) (K : Surface p) :=
  evaluate p (diagTest X K) = 0 ∧ evaluate p (mixedTest X K) = 0

lemma evaluated (X : Model p) (K : Surface p) (L : Form)
    (he : ∀ A B, evaluate p (K A B) = bil L (seed A) (seed B)) :
    Evaluated X K ↔ round (seed (normal X)) (seed (Line.grad X.b)) L := by
  simp only [Evaluated,diagTest,mixedTest,map_sub,map_mul,map_add,he,seed_tangent,seed_field,seed_dot]
  rfl

lemma evaluated_first (X : Model p) : Evaluated X (principal X) ↔ isotropic X :=
  evaluated X _ _ (eval_first X)

lemma evaluated_last (X : Model p) : Evaluated X (corrected X) ↔ exceptional X :=
  evaluated X _ _ (eval_last X)

end Heat.Helmholtz.Singular
