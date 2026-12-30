module

public import Heat.Helmholtz.SingularTest

@[expose] public section

/-! Values and first derivatives of the symbol vector fields at the chosen point. -/

noncomputable section
namespace Heat.Helmholtz.Singular
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

open Recovery (Cube Harmonic Kernel metric_formula)

variable {R S : Cube} {n b₀ x y z : Point}

open Null (germs diff diff_add diff_sub diff_mul diff_const diff_neg)
open Line (evaluate grad_sub)
open Umbilic (Vec walk H speed H_symm grad_add grad_mul transport walk_zero walk_const
    walk_add walk_sub walk_mul walk_dot transport_add transport_sub transport_smul)
open Recovery (Model Law System linear traced RowsHold)

variable {p : Point} {I : Ideal (germs p)} {X Y : Model p} {M : Law}
  {N A B U V W : Vec p} {a b c d f g t u v w : germs p}

def seed (X : Vec p) : Point := fun j => evaluate p (X j)

def derivative (X : Vec p) : Form := fun i j => evaluate p (Line.grad (X j) i)

def outer (n m : Point) : Form := fun i => (n i) • m

lemma seed_sub (X Y : Vec p) : seed (X-Y) = seed X-seed Y := by
  funext j
  exact map_sub (evaluate p) _ _

lemma seed_smul (f : germs p) (X : Vec p) : seed (f • X) = (evaluate p f) • seed X := by
  funext j
  exact map_mul (evaluate p) _ _

lemma derivative_sub (X Y : Vec p) : derivative (X-Y) = derivative X - derivative Y := by
  funext i j
  simp only [derivative,Pi.sub_apply,grad_sub,map_sub]

lemma derivative_smul (f : germs p) (X : Vec p) :
    derivative (f • X) = outer (seed (Line.grad f)) (seed X) +
      (evaluate p f) • derivative X := by
  funext i j
  simp only [derivative,outer,seed,Pi.smul_apply,smul_eq_mul,grad_mul,Pi.add_apply,
    map_add,map_mul]
  ring

lemma harm_sub (h : Harmonic R) (k : Harmonic S) (v : ℝ) : Harmonic (R-v • S) := by
  refine ⟨fun i j l => ?_,fun i j l => ?_,fun i => ?_⟩
  · simp only [Pi.sub_apply,Pi.smul_apply,h.left i j,k.left i j]
  · simp only [Pi.sub_apply,Pi.smul_apply,h.right i j,k.right i j]
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_sub_distrib,←Finset.mul_sum,
    h.trace,k.trace,mul_zero,sub_zero]

lemma seed_neg (X : Vec p) : seed (-X) = -seed X := by
  funext j
  exact map_neg (evaluate p) _

lemma derivative_neg (X : Vec p) : derivative (-X) = -derivative X := by
  funext i j
  simp only [derivative,Line.grad,Pi.neg_apply,diff_neg,map_neg]

lemma contract_add (L K : Form) (R : Cube) (i : Fin 3) :
    contract (L+K) R i = contract L R i + contract K R i := by
  simp only [contract,Pi.add_apply,add_mul,Finset.sum_add_distrib]

lemma contract_sub (L K : Form) (R : Cube) (i : Fin 3) :
    contract (L-K) R i = contract L R i - contract K R i := by
  simp only [contract,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]

lemma contract_neg (L : Form) (R : Cube) (i : Fin 3) :
    contract (-L) R i = -contract L R i := by
  simp only [contract,Pi.neg_apply,neg_mul,Finset.sum_neg_distrib]

lemma contract_smul (L : Form) (R : Cube) (v : ℝ) (i : Fin 3) :
    contract (v • L) R i = v * contract L R i := by
  simp only [contract,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

lemma contract_diff (L : Form) (R S : Cube) (v : ℝ) (i : Fin 3) :
    contract L (R-v • S) i = contract L R i - v * contract L S i := by
  simp only [contract,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_sub,Finset.sum_sub_distrib,
    Finset.mul_sum,mul_left_comm v]

end Heat.Helmholtz.Singular
