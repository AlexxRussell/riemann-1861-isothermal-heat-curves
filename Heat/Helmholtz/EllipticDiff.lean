module

public import Heat.Helmholtz.EllipticGerm

@[expose] public section

/-! The three commuting complexified coordinate derivatives. -/

noncomputable section
namespace Heat.Helmholtz.Elliptic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff ComplexConjugate

open Null (germs diff)
open Line (evaluate)

variable {p : Point} {f g h k l m u v w z : Q p} {A B C D E F N T L : V p}
  {i j : Fin 3} {a b : germs p}

def G (f : Q p) : V p := fun i => ⟨Line.grad f.re i,Line.grad f.im i⟩

lemma G_re (f : Q p) (i : Fin 3) : (G f i).re = Line.grad f.re i := rfl
lemma G_im (f : Q p) (i : Fin 3) : (G f i).im = Line.grad f.im i := rfl

lemma G_emb (a : germs p) (i : Fin 3) : G (emb p a) i = emb p (Line.grad a i) := by
  apply eq <;> simp [G_re,G_im,emb_re,emb_im,Line.grad]

lemma G_add (f g : Q p) : G (f+g) = G f + G g := by
  funext i
  apply eq <;> simp [G_re,G_im,Line.grad]

lemma G_sub (f g : Q p) : G (f-g) = G f - G g := by
  funext i
  apply eq <;> simp [G_re,G_im,Line.grad]

lemma G_neg (f : Q p) : G (-f) = -G f := by
  funext i
  apply eq <;> simp [G_re,G_im,Line.grad]

lemma G_mul (f g : Q p) : G (f*g) = g • G f + f • G g := by
  funext i
  apply eq <;> simp only [G_re,G_im,real_mul,imag_mul,Pi.add_apply,
    QuadraticAlgebra.re_add,QuadraticAlgebra.im_add,Pi.smul_apply,smul_eq_mul,Line.grad,
    Null.diff_mul,Null.diff_sub,Null.diff_add] <;> ring

lemma G_zero : G (0 : Q p) = 0 := by
  have hh := G_sub (0:Q p) 0
  simpa only [sub_self] using hh

lemma G_one : G (1 : Q p) = 0 := by
  have hh := G_mul (1:Q p) 1
  rw [one_mul,one_smul] at hh
  exact (add_left_cancel ((add_zero _).trans hh)).symm

lemma G_two : G (2 : Q p) = 0 := by rw [← one_add_one_eq_two,G_add,G_one,zero_add]

lemma G_imag : G (imag p) = 0 := by
  have h : Line.grad (1 : germs p) = 0 := Umbilic.grad_const _ 1
  funext i
  apply eq <;> simp only [G_re,G_im,imag,h,Pi.zero_apply,QuadraticAlgebra.re_zero,
    QuadraticAlgebra.im_zero]
  exact Line.diff_zero _

lemma G_comm (f : Q p) (i j : Fin 3) : G (G f i) j = G (G f j) i := by
  apply eq <;> simp only [G_re,G_im,Line.grad] <;> exact Null.comm _ _ _

def Ghom (i : Fin 3) : Q p →+ Q p where
  toFun f := G f i
  map_zero' := by rw [G_zero]; rfl
  map_add' f g := by rw [G_add]; rfl

lemma G_sum {ι : Type*} [Fintype ι] (f : ι → Q p) (i : Fin 3) :
    G (∑ j, f j) i = ∑ j, G (f j) i := map_sum (Ghom i) f _

end Heat.Helmholtz.Elliptic
