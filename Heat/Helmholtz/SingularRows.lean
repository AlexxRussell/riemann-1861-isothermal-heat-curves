module

public import Heat.Helmholtz.SingularSeed

@[expose] public section

/-! The singular Gram direction gives two successive real harmonic cubics with the same normal. -/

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

def normal (X : Model p) := Line.grad X.a - X.V 0 0 • Line.grad X.b
def pivot (X : Model p) := evaluate p (X.V 0 0)
def first (X : Model p) := derivative (Line.grad X.a) - pivot X • derivative (Line.grad X.b)
def last (X : Model p) := first X - (2 : ℝ) • outer (seed (Line.grad (X.V 0 0))) (seed (Line.grad X.b))

def singular (X : Model p) := X.U 0 0 = (X.V 0 0)^2

lemma seed_normal (X : Model p) :
    seed (normal X) = seed (Line.grad X.a) - pivot X • seed (Line.grad X.b) := by
  rw [normal,seed_sub,seed_smul]
  rfl

lemma seed_square (h : singular X) :
    seed ((-X.U 0 0) • Line.grad X.b) = (-(pivot X)^2) • seed (Line.grad X.b) := by
  rw [seed_smul,map_neg,show X.U 0 0 = _ from h,map_pow]
  rfl

lemma derivative_square (h : singular X) :
    derivative ((-X.U 0 0) • Line.grad X.b) =
      -(pivot X ^ 2 • derivative (Line.grad X.b) + (2*pivot X) •
        outer (seed (Line.grad (X.V 0 0))) (seed (Line.grad X.b))) := by
  funext i j
  rw [show X.U 0 0 = _ from h,neg_smul,derivative_neg]
  simp only [derivative,outer,pivot,seed,Pi.neg_apply,Pi.smul_apply,smul_eq_mul,sq,
    grad_mul,Pi.add_apply,map_add,map_mul]
  ring

lemma seed_double (X : Model p) :
    seed (Line.grad X.a - (2*X.V 0 0) • Line.grad X.b) =
      seed (Line.grad X.a) - (2*pivot X) • seed (Line.grad X.b) := by
  rw [seed_sub,seed_smul,map_mul,map_ofNat]
  rfl

lemma derivative_double (X : Model p) :
    derivative (Line.grad X.a - (2*X.V 0 0) • Line.grad X.b) =
      derivative (Line.grad X.a) - ((2*pivot X) • derivative (Line.grad X.b) +
        (2 : ℝ) • outer (seed (Line.grad (X.V 0 0))) (seed (Line.grad X.b))) := by
  funext i j
  rw [derivative_sub,two_mul]
  simp only [derivative,outer,pivot,seed,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    grad_add,grad_mul,Pi.add_apply,map_add,map_mul]
  ring

lemma linear_rows (h : RowsHold A B R S) (i j : Fin 3) :
    seed A ⬝ᵥ R i j + seed B ⬝ᵥ S i j = 0 := h.first i j

lemma traced_rows (h : RowsHold A B R S) (i : Fin 3) :
    contract (derivative A) R i + contract (derivative B) S i = 0 := h.second i

lemma first_rad (hx : singular X) (h : Kernel X R S) :
    rad (R-pivot X • S) (seed (normal X)) := by
  intro i j
  have he := linear_rows h.square i j
  have hf := linear_rows h.mixed i j
  rw [seed_square hx,smul_dotProduct,smul_eq_mul] at he
  rw [seed_double,sub_dotProduct,smul_dotProduct,smul_eq_mul] at hf
  simp only [seed_normal,Pi.sub_apply,Pi.smul_apply,dotProduct_sub,dotProduct_smul,
    sub_dotProduct,smul_dotProduct,smul_eq_mul]
  linear_combination he - pivot X * hf

lemma first_trace (hx : singular X) (h : Kernel X R S) (i : Fin 3) :
    contract (first X) (R-pivot X • S) i = 0 := by
  have he := traced_rows h.square i
  have hf := traced_rows h.mixed i
  rw [derivative_square hx,contract_neg,contract_add,contract_smul,contract_smul] at he
  rw [derivative_double,contract_sub,contract_add,contract_smul,contract_smul] at hf
  simp only [first,contract_sub,contract_smul,contract_diff]
  linear_combination he - pivot X * hf

end Heat.Helmholtz.Singular
