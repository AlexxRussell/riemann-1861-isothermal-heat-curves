module

public import Heat.Helmholtz.RootsVertical

@[expose] public section

/-! A single real quadratic condition detects a mixed characteristic on either sheet. -/

noncomputable section
namespace Heat.Helmholtz.Roots
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

open Recovery (Harmonic)
open Singular (Vec3 Mat3 Ten3 part trans rad size)

open Recovery (Cube)
open Singular (Form bil contract skew shear horiz)

variable {R S : Cube} {A B P Q : Point} {z w a b c : ℂ}

open Recovery (Model Law System Rows Kernel)
open Null (germs)
open Line (evaluate)
open Singular (seed derivative pivot seed_dot)
open Umbilic (H walk)

variable {p : Point} {X Y : Model p} {M : Law}

lemma pencil_bil (L K : Singular.Form) (z : ℂ) (A B : Point) :
    bil (pencil L K z) (vec A) (vec B) = ↑(bil L A B) + z * ↑(bil K A B) := by
  rw [← vec_bil,← vec_bil]
  simp only [pencil,Singular.bil_sum,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,
    mul_add,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc,mul_left_comm z]

lemma mixed_form (A B : Vec3 ℂ) (z : ℂ) (L : Mat3 ℂ)
    (ha : bil L A (trans A B) = bil L (trans A B) A)
    (hb : bil L B (trans A B) = bil L (trans A B) B)
    (he : bil L (trans A B) A + z * bil L (trans A B) B = 0) :
    shear (arm A B z) B L =
      2*(arm A B z ⬝ᵥ arm A B z)*bil L (trans A B) B := by
  rw [shear,arm_cross,horiz]
  let c := arm A B z ⬝ᵥ B
  let d := arm A B z ⬝ᵥ arm A B z
  have hh (X Y Z : Vec3 ℂ) :
      bil L Z (d • X-c • Y) = d*bil L Z X - c*bil L Z Y := by
    simp only [bil,smul_eq_mul,dotProduct_sub,
      dotProduct_smul]
    simp only [dotProduct,Finset.mul_sum,Finset.sum_sub_distrib,mul_sub,
      mul_left_comm d,mul_left_comm c]
  have hk (T : Vec3 ℂ) :
      bil L T (arm A B z) = bil L T A + z*bil L T B := by
    simp only [Singular.bil_sum,arm,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,
      Finset.sum_add_distrib,Finset.mul_sum,mul_left_comm z]
  have hl (X Y Z : Vec3 ℂ) :
      bil L (d • X-c • Y) Z = d*bil L X Z - c*bil L Y Z := by
    rw [bil,sub_dotProduct,smul_dotProduct,smul_dotProduct]
    rfl
  have hm (T : Vec3 ℂ) :
      bil L (arm A B z) T = bil L A T + z*bil L B T := by
    rw [bil,arm,add_dotProduct,smul_dotProduct]
    rfl
  rw [hl,hh,hk,hm,ha,hb,he]
  unfold d
  ring

lemma Root.off_eq (hz : Root X z) (h : System M X) :
    off X z = (z-opp X z) * (2*radius X z *
      (↑(evaluate p (leanA X)) + z*↑(evaluate p (leanB X)))) := by
  have ht : trans (axisA X) (axisB X) = seed X.field := (Singular.seed_cross _ _).symm
  rw [off,normal,mixed_form]
  · rw [vec_cross,ht,pencil_bil]
    simp only [formA,formB,axisB,← Singular.eval_H]
    rfl
  · rw [vec_cross,ht,pencil_bil,pencil_bil]
    simp only [formA,formB,axisA,← Singular.eval_H]
    rw [Umbilic.H_symm X.a X.field,Umbilic.H_symm X.b X.field]
  · rw [vec_cross,ht,pencil_bil,pencil_bil]
    simp only [formA,formB,axisB,← Singular.eval_H]
    rw [Umbilic.H_symm X.a X.field,Umbilic.H_symm X.b X.field]
  rw [vec_cross,ht,pencil_bil,pencil_bil]
  simp only [formA,formB,axisA,axisB,← Singular.eval_H]
  exact hz.slope h

lemma Root.tilt (hz : Root X z) (h : System M X) (hn : coeff X.U 0 0 ≠ pivot X ^ 2)
    (hb : off X z = 0) :
    ↑(evaluate p (leanA X)) + z*↑(evaluate p (leanB X)) = 0 := by
  rw [hz.off_eq h] at hb
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hb).resolve_left (sub_ne_zero.mpr (hz.distinct hn)))).resolve_left
    (mul_ne_zero two_ne_zero (hz.radius_ne h))

end Heat.Helmholtz.Roots
