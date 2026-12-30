module

public import Heat.Helmholtz.ShapeRay

@[expose] public section

/-! Embedding constant complex vectors and integrating fields with zero derivative. -/

noncomputable section
namespace Heat.Helmholtz.Elliptic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff ComplexConjugate

open Null (germs diff)
open Line (evaluate)

variable {p : Point} {f g h k l m u v w z : Q p} {A B C D E F N T L : V p}
  {i j : Fin 3} {a b : germs p}

open Recovery (Model Law System Rows)
open Singular (Vec3 Mat3)
open Roots (vec mat)

variable {M : Law} {X Y : Model p} {U W : Umbilic.Vec p}

variable {Y₀ : V p}

open Singular (direction Components)
open Umbilic (walk speed)

variable {P R : V p} {α β γ : Q p}

def number (p : Point) : ℂ →+* Q p where
  toFun z := ⟨Null.const p z.re,Null.const p z.im⟩
  map_zero' := by apply eq <;> simp
  map_one' := by apply eq <;> simp [QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
  map_add' f g := by apply eq <;> simp
  map_mul' f g := by
    apply eq <;> simp only [real_mul,imag_mul,Complex.mul_re,Complex.mul_im,
      map_sub,map_mul,map_add]

def fixedV (p : Point) (D : Vec3 ℂ) : V p := fun i => number p (D i)

lemma ev_number (p : Point) (z : ℂ) : ev p (number p z) = z := by
  apply Complex.ext <;> simp [ev_re,ev_im,number,Line.evaluate_const]

lemma G_number (p : Point) (z : ℂ) : G (number p z) = 0 := by
  funext i
  apply eq <;> simp [G_re,G_im,number,Umbilic.grad_const]

lemma along_number (A : V p) (z : ℂ) : along A (number p z) = 0 := by
  rw [along,G_number,dotProduct_zero]

lemma value_fixed (p : Point) (D : Vec3 ℂ) : value (fixedV p D) = D :=
  funext fun i => ev_number p (D i)

lemma move_fixed (A : V p) (D : Vec3 ℂ) : move A (fixedV p D) = 0 :=
  funext fun i => along_number A (D i)

lemma fixed_dot (p : Point) (A B : Vec3 ℂ) :
    fixedV p A ⬝ᵥ fixedV p B = number p (A ⬝ᵥ B) := by
  simp only [fixedV,dotProduct,map_sum,map_mul]

lemma real_constant (ha : ∀ U, walk U a = 0) : a = Null.const p (evaluate p a) := by
  apply Singular.Follows.same (L:=0)
  · intro U
    rw [ha,Pi.zero_apply,zero_mul]
  · intro U
    rw [Umbilic.walk_const,Pi.zero_apply,zero_mul]
  rw [Line.evaluate_const]

lemma constant (hf : ∀ A, along A f = 0) : f = number p (ev p f) := by
  apply eq
  · apply real_constant
    intro U
    rw [← (along_components U f).1,hf,QuadraticAlgebra.re_zero]
  apply real_constant
  intro U
  rw [← (along_components U f).2,hf,QuadraticAlgebra.im_zero]

lemma constant_vector (h : ∀ A, move A N = 0) : N = fixedV p (value N) :=
  funext fun i => constant (f:=N i) (fun A => congrFun (h A) i)

lemma constant_line (A : Vec3 ℂ) : G (fixedV p A ⬝ᵥ spatial p) = fixedV p A := by
  funext i
  rw [← base_dot (G _) i,← along,along_dot,move_fixed,move_spatial,zero_dotProduct,zero_add,
    dotProduct_comm,base_dot]

end Heat.Helmholtz.Elliptic
