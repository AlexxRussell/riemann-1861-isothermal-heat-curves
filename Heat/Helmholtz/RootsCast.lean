module

public import Heat.Helmholtz.RootsPlane

@[expose] public section

/-! Complexification of the two real trace-free symmetric tensors and their contractions. -/

noncomputable section
namespace Heat.Helmholtz.Roots
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

open Recovery (Harmonic)
open Singular (Vec3 Mat3 Ten3 part trans rad size)

open Recovery (Cube)
open Singular (Form bil contract skew shear horiz)

variable {R S : Cube} {A B P Q : Point} {z w a b c : ℂ}

def vec (A : Point) : Vec3 ℂ := fun i => A i
def mat (L : Singular.Form) : Mat3 ℂ := fun i => vec (L i)
def ten (R : Cube) : Ten3 ℂ := fun i => mat (R i)
def poly (R S : Cube) (z : ℂ) : Ten3 ℂ := ten R + z • ten S
def pencil (L K : Singular.Form) (z : ℂ) : Mat3 ℂ := mat L + z • mat K

lemma vec_dot (A B : Point) : vec A ⬝ᵥ vec B = ↑(A ⬝ᵥ B) := by
  simp only [dotProduct,vec,Complex.ofReal_sum,Complex.ofReal_mul]

lemma vec_cross (A B : Point) : trans (vec A) (vec B) = vec (trans A B) := by
  funext i
  fin_cases i <;> simp [vec,Singular.trans,crossProduct]

lemma vec_size (A B : Point) : size (vec A) (vec B) = ↑(size A B) := by
  rw [size,vec_cross,vec_dot]
  rfl

lemma vec_bil (L : Singular.Form) (A B : Point) : bil (mat L) (vec A) (vec B) = ↑(bil L A B) := by
  simp only [Singular.bil_sum,vec,mat,Complex.ofReal_sum,Complex.ofReal_mul]

lemma vec_contract (L : Singular.Form) (R : Cube) (i : Fin 3) :
    contract (mat L) (ten R) i = ↑(contract L R i) := by
  simp only [contract,ten,mat,vec,Complex.ofReal_sum,Complex.ofReal_mul]

lemma vec_part (R : Cube) (A B : Point) : part (ten R) (vec A) (vec B) = vec (part R A B) :=
  funext fun i => vec_bil (R i) A B

lemma harmonic (h : Harmonic R) (k : Harmonic S) (z : ℂ) : Harmonic (poly R S z) := by
  refine ⟨fun i j l => ?_,fun i j l => ?_,fun i => ?_⟩
  · simp only [poly,ten,mat,vec,Pi.add_apply,Pi.smul_apply,h.left i j,k.left i j]
  · simp only [poly,ten,mat,vec,Pi.add_apply,Pi.smul_apply,h.right i j,k.right i j]
  simp only [poly,ten,mat,vec,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,
    ← Finset.mul_sum,← Complex.ofReal_sum,h.trace,k.trace,Complex.ofReal_zero,mul_zero,add_zero]

lemma both_zero (hz : z ≠ w) (h : poly R S z = 0) (k : poly R S w = 0) : R = 0 ∧ S = 0 := by
  have hs : S = 0 := by
    funext i j l
    have hh := congrFun (congrFun (congrFun h i) j) l
    have hk := congrFun (congrFun (congrFun k i) j) l
    simp only [poly,ten,mat,vec,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hh hk
    apply Complex.ofReal_injective
    simp only [Pi.zero_apply,Complex.ofReal_zero]
    apply mul_left_cancel₀ (sub_ne_zero.mpr hz)
    linear_combination hh-hk
  refine ⟨?_,hs⟩
  funext i j l
  have hh := congrFun (congrFun (congrFun h i) j) l
  simpa [poly,hs,ten,mat,vec] using hh

lemma poly_part (R S : Cube) (z : ℂ) (A B : Point) :
    part (poly R S z) (vec A) (vec B) = vec (part R A B) + z • vec (part S A B) := by
  rw [← vec_part,← vec_part]
  funext i
  simp only [part,poly,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Singular.bil_sum,
    add_mul,mul_add,Finset.sum_add_distrib,mul_assoc,mul_left_comm z,Finset.mul_sum]

lemma poly_contract (L K : Singular.Form) (R S : Cube) (z : ℂ) (i : Fin 3) :
    contract (pencil L K z) (poly R S z) i =
      ↑(contract L R i) + z * ↑(contract K R i) +
      z * (↑(contract L S i) + z * ↑(contract K S i)) := by
  rw [← vec_contract,← vec_contract,← vec_contract,← vec_contract]
  simp only [contract,pencil,poly,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

end Heat.Helmholtz.Roots
