module

public import Heat.Helmholtz.SingularPair

@[expose] public section

/-! The Gram curve of every regular pair has a rank-one direction. -/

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

def gramVec (a b : germs p) : Vec p :=
  ![Umbilic.speed a,Line.grad a ⬝ᵥ Line.grad b,Umbilic.speed b]

def alongGram (a b : germs p) := D (direction a b) (gramVec a b)

def secondGram (a b : germs p) := D (direction a b) (alongGram a b)

def column (u v : germs p) : Vec p := ![u*u,u*v,v*v]

lemma Components.product (hf : Components m h f u v) (hg : Components m h g w z)
    (he : walk (Line.grad m) h = 0) :
    Line.grad f ⬝ᵥ Line.grad g =
      Umbilic.speed m*(u*w) + Umbilic.speed h*(v*z) := by
  rw [walk] at he
  simp only [hf.grad,hg.grad,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,dotProduct_comm (Line.grad h) (Line.grad m),he,Umbilic.speed]
  ring

lemma Components.gram (hf : Components m h f u v) (hg : Components m h g w z)
    (he : walk (Line.grad m) h = 0) :
    gramVec f g = Umbilic.speed m • column u w + Umbilic.speed h • column v z := by
  funext i
  fin_cases i
  · exact hf.product hf he
  · exact hf.product hg he
  exact hg.product hg he

lemma column_fixed (hu : walk U u = 0) (hv : walk U v = 0) : D U (column u v) = 0 := by
  funext i
  fin_cases i <;> simp [Umbilic.transport,column,walk_mul,hu,hv]

lemma Angular.gram_first (a : Angular m h κ r s) (hf : Components m h f u v)
    (hg : Components m h g w z) :
    alongGram f g = walk (direction f g) (Umbilic.speed h) • column v z := by
  have hw (x : germs p) (hx : walk (direction m h) x = 0) :
      walk (direction f g) x = 0 := by rw [hf.pair hg,walk_scalar,hx,mul_zero]
  rw [alongGram,hf.gram hg a.invariant,transport_add,transport_smul,transport_smul,
    column_fixed (hw _ hf.left) (hw _ hg.left),column_fixed (hw _ hf.right) (hw _ hg.right),
    hw _ (a.axis.speed_along.walk _ (direction_left m h))]
  simp

lemma Angular.gram_second (a : Angular m h κ r s) (hf : Components m h f u v)
    (hg : Components m h g w z) :
    secondGram f g =
      walk (direction f g) (walk (direction f g) (Umbilic.speed h)) • column v z := by
  have hw (x : germs p) (hx : walk (direction m h) x = 0) :
      walk (direction f g) x = 0 := by rw [hf.pair hg,walk_scalar,hx,mul_zero]
  rw [secondGram,a.gram_first hf hg,transport_smul,column_fixed (hw _ hf.right) (hw _ hg.right),
    smul_zero,add_zero]

end Heat.Helmholtz.Singular
