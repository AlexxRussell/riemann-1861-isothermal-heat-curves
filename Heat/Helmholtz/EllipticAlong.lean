module

public import Heat.Helmholtz.EllipticDiff

@[expose] public section

/-! Directional derivatives and the bilinear Euclidean connection over complex analytic germs. -/

noncomputable section
namespace Heat.Helmholtz.Elliptic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff ComplexConjugate

open Null (germs diff)
open Line (evaluate)

variable {p : Point} {f g h k l m u v w z : Q p} {A B C D E F N T L : V p}
  {i j : Fin 3} {a b : germs p}

def along (A : V p) (f : Q p) := A ⬝ᵥ G f
def move (A B : V p) : V p := fun i => along A (B i)
def hess (f : Q p) (A B : V p) := move A (G f) ⬝ᵥ B

lemma along_add (A : V p) (f g : Q p) : along A (f+g) = along A f + along A g := by
  rw [along,G_add,dotProduct_add]
  rfl

lemma along_sub (A : V p) (f g : Q p) : along A (f-g) = along A f - along A g := by
  rw [along,G_sub,dotProduct_sub]
  rfl

lemma along_neg (A : V p) (f : Q p) : along A (-f) = -along A f := by
  rw [along,G_neg,dotProduct_neg]
  rfl

lemma along_mul (A : V p) (f g : Q p) :
    along A (f*g) = along A f * g + f * along A g := by
  rw [along,G_mul,dotProduct_add,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    mul_comm g]
  rfl

lemma along_sq (A : V p) (f : Q p) : along A (f^2) = 2*f*along A f := by
  rw [sq,along_mul]
  ring

lemma along_zero (A : V p) : along A 0 = 0 := by rw [along,G_zero,dotProduct_zero]
lemma along_one (A : V p) : along A 1 = 0 := by rw [along,G_one,dotProduct_zero]
lemma along_two (A : V p) : along A 2 = 0 := by rw [along,G_two,dotProduct_zero]

lemma along_dot (A B C : V p) :
    along A (B ⬝ᵥ C) = move A B ⬝ᵥ C + B ⬝ᵥ move A C := by
  simp only [dotProduct,Fin.sum_univ_three,move,along_mul,along_add]
  ring

lemma along_norm (A B : V p) : along A (B ⬝ᵥ B) = 2*(move A B ⬝ᵥ B) := by
  rw [along_dot,dotProduct_comm B,two_mul]

lemma move_add (A B C : V p) : move A (B+C) = move A B + move A C :=
  funext fun _ => along_add _ _ _

lemma move_sub (A B C : V p) : move A (B-C) = move A B - move A C :=
  funext fun _ => along_sub _ _ _

lemma move_smul (A B : V p) (f : Q p) :
    move A (f • B) = along A f • B + f • move A B :=
  funext fun _ => along_mul _ _ _

lemma move_add_left (A B C : V p) : move (A+B) C = move A C + move B C :=
  funext fun i => add_dotProduct A B (G (C i))

lemma move_sub_left (A B C : V p) : move (A-B) C = move A C - move B C :=
  funext fun i => sub_dotProduct A B (G (C i))

lemma move_smul_left (A B : V p) (f : Q p) : move (f • A) B = f • move A B :=
  funext fun i => smul_dotProduct f A (G (B i))

lemma hess_symm (f : Q p) (A B : V p) : hess f A B = hess f B A := by
  simp only [hess,move,along,dotProduct,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [G_comm f i]
  ring

end Heat.Helmholtz.Elliptic
