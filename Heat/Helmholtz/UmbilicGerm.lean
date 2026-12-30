module

public import Heat.Helmholtz.ConicSeed

@[expose] public section

/-! Vector calculus on analytic germs in three spatial dimensions. -/

noncomputable section
namespace Heat.Helmholtz.Umbilic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line (pack grad_at grad_sub cross_pack dot_pack evaluate evaluate_at lap Eigen)
open Conic (RegularGerm inverse_of_value parallel_grad parallel_pair)


abbrev Vec (p : Point) := Fin 3 → germs p

variable {p : Point}

def walk (X : Vec p) (f : germs p) := X ⬝ᵥ Line.grad f
def transport (X Y : Vec p) : Vec p := fun i => walk X (Y i)
def H (f : germs p) (X Y : Vec p) := transport X (Line.grad f) ⬝ᵥ Y
def speed (f : germs p) := Line.grad f ⬝ᵥ Line.grad f

lemma grad_const (p : Point) (r : ℝ) : Line.grad (const p r) = 0 := by
  funext i
  exact diff_const (axis i) r

lemma grad_add (f g : germs p) : Line.grad (f + g) = Line.grad f + Line.grad g := by
  funext i
  exact diff_add _ _ _

lemma grad_mul (f g : germs p) : Line.grad (f * g) = g • Line.grad f + f • Line.grad g := by
  funext i
  simp only [Line.grad,diff_mul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma walk_const (X : Vec p) (r : ℝ) : walk X (const p r) = 0 := by
  rw [walk,grad_const,dotProduct_zero]

lemma walk_zero (X : Vec p) : walk X 0 = 0 := walk_const X 0

lemma walk_add (X : Vec p) (f g : germs p) : walk X (f+g) = walk X f + walk X g := by
  rw [walk,grad_add,dotProduct_add]
  rfl

lemma walk_sub (X : Vec p) (f g : germs p) : walk X (f-g) = walk X f - walk X g := by
  rw [walk,grad_sub,dotProduct_sub]
  rfl

lemma walk_mul (X : Vec p) (f g : germs p) :
    walk X (f*g) = walk X f*g + f*walk X g := by
  simp only [walk,grad_mul,dotProduct_add,dotProduct_smul,smul_eq_mul]
  ring

lemma walk_dot (X Y Z : Vec p) :
    walk X (Y ⬝ᵥ Z) = transport X Y ⬝ᵥ Z + Y ⬝ᵥ transport X Z := by
  simp only [dotProduct,Fin.sum_univ_three,transport,walk_mul,walk_add]
  ring

lemma transport_add (X Y Z : Vec p) :
    transport X (Y + Z) = transport X Y + transport X Z :=
  funext fun i => walk_add X (Y i) (Z i)

lemma transport_sub (X Y Z : Vec p) :
    transport X (Y - Z) = transport X Y - transport X Z :=
  funext fun i => walk_sub X (Y i) (Z i)

lemma transport_smul (X Y : Vec p) (f : germs p) :
    transport X (f • Y) = (walk X f) • Y + f • transport X Y :=
  funext fun i => walk_mul X f (Y i)

lemma H_symm (f : germs p) (X Y : Vec p) : H f X Y = H f Y X := by
  simp only [H,transport,walk,Line.grad,dotProduct,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [comm (axis i) (axis j)]
  ring

lemma speed_diff (f : germs p) (X : Vec p) : walk X (speed f) = 2 * H f X (Line.grad f) := by
  rw [speed,walk_dot,dotProduct_comm (Line.grad f),two_mul]
  rfl

end Heat.Helmholtz.Umbilic
