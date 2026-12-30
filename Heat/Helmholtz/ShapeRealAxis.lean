module

public import Heat.Helmholtz.ShapeFixed

@[expose] public section

/-! The real and imaginary parts of a nonzero null vector in three dimensions are orthogonal with equal positive length. -/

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

lemma real_axis (D : Vec3 ℂ) (hn : D ≠ 0) (hz : D ⬝ᵥ D = 0) :
    ∃ A : Point, A ⬝ᵥ A = 1 ∧ vec A ⬝ᵥ D = 0 := by
  let P : Point := fun i => (D i).re
  let R : Point := fun i => (D i).im
  have he : D = vec P + Complex.I • vec R := by
    funext i
    apply Complex.ext <;> simp [P,R,vec]
  rw [he,add_dotProduct,dotProduct_add,dotProduct_add,smul_dotProduct,dotProduct_smul,
    dotProduct_smul,smul_dotProduct,dotProduct_comm (vec R) (vec P),
    Roots.vec_dot,Roots.vec_dot,Roots.vec_dot] at hz
  have hp : P ⬝ᵥ P = R ⬝ᵥ R := by
    have hr := congrArg Complex.re hz
    simp [smul_eq_mul] at hr
    linarith
  have hv : P ⬝ᵥ R = 0 := by
    have hr := congrArg Complex.im hz
    simp [smul_eq_mul] at hr
    linarith
  have hu : R ⬝ᵥ R ≠ 0 := by
    intro h
    have hp₀ := dotProduct_self_eq_zero.mp (hp.trans h)
    have hr₀ := dotProduct_self_eq_zero.mp h
    apply hn
    rw [he,hp₀,hr₀]
    funext i
    simp [vec]
  let A := (R ⬝ᵥ R)⁻¹ • (P ⨯₃ R)
  have hP : A ⬝ᵥ P = 0 := by
    rw [show A = _ from rfl,smul_dotProduct,dotProduct_comm (P ⨯₃ R),dot_self_cross,smul_zero]
  have hR : A ⬝ᵥ R = 0 := by
    rw [show A = _ from rfl,smul_dotProduct,dotProduct_comm (P ⨯₃ R),dot_cross_self,smul_zero]
  refine ⟨A,?_,?_⟩
  · rw [show A = _ from rfl,smul_dotProduct,dotProduct_smul,cross_dot_cross,hp,hv,zero_mul,
      sub_zero,smul_eq_mul,smul_eq_mul]
    field_simp
  rw [he,dotProduct_add,dotProduct_smul,Roots.vec_dot,Roots.vec_dot,hP,hR]
  simp

end Heat.Helmholtz.Elliptic
