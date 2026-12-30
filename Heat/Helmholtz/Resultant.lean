module

public import Heat.Helmholtz.BasicDescent

@[expose] public section

/-! For a normalized Gram line in the positive definite cone,
the resultant is a sum of squares. It is strictly positive exactly
when the line misses the origin. -/

noncomputable section
namespace Heat.Helmholtz.Fiber
open Flows Real Matrix Set Filter MeasureTheory
open scoped Topology ContDiff


def resultant (C D : Point) := C 0^2 - 4*C 0*C 1*D 1 + 4*C 1^2*D 0

lemma resultant_identity (C D : Point) (r : ℝ) (h₀ : C 2 = 0) (h₁ : D 2 = 1) :
    let G := C + r • D
    r^2 * resultant C D =
      (r*C 0 - 2*G 1*C 1)^2 + 4*C 1^2*(G 0*G 2 - G 1^2) := by
  simp only [resultant,Pi.add_apply,Pi.smul_apply,smul_eq_mul,h₀,h₁]
  ring

lemma resultant_pos {C D : Point} {r : ℝ} (h₀ : C 2 = 0) (h₁ : D 2 = 1)
    (hn : C ≠ 0) (hp : let G := C + r • D; 0 < G 0*G 2 - G 1^2) :
    0 < resultant C D := by
  by_cases h : C 1 = 0
  · have h' : C 0 ≠ 0 := by
      intro he
      apply hn
      funext i
      fin_cases i <;> assumption
    simpa [resultant,h] using sq_pos_of_ne_zero h'
  apply pos_of_mul_pos_right _ (sq_nonneg r)
  rw [resultant_identity C D r h₀ h₁]
  exact add_pos_of_nonneg_of_pos (sq_nonneg _)
    (mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero h)) hp)

def parameter (a b : Scalar) : Scalar := fun y => gram a b y 2

def slope (a b : Scalar) : Field3 := fun y i => ratio (first a b) 2 i y

def offset (a b : Scalar) : Field3 := fun y => gram a b y - parameter a b y • slope a b y

lemma gram_eq (a b : Scalar) (x : Point) :
    gram a b x = offset a b x + parameter a b x • slope a b x :=
  (sub_add_cancel _ _).symm

variable {a b : Scalar} {x : Point}

lemma slope_eq (a b : Scalar) (x : Point) :
    slope a b x = (first a b x 2)⁻¹ • first a b x :=
  funext fun _ => div_eq_inv_mul _ _

lemma offset_ne (hv : variation a b x ≠ 0) : offset a b x ≠ 0 := by
  intro hh
  obtain he := gram_eq a b x
  rw [hh,zero_add,slope_eq] at he
  apply hv
  rw [variation,he,map_smul,map_smul,LinearMap.smul_apply,LinearMap.smul_apply,
    cross_self,smul_zero,smul_zero]

lemma slope_last (hn : first a b x 2 ≠ 0) : slope a b x 2 = 1 := div_self hn

lemma offset_last (hn : first a b x 2 ≠ 0) : offset a b x 2 = 0 := by
  rw [offset,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,slope_last hn,mul_one,parameter,sub_self]

lemma positive_resultant (hn : first a b x 2 ≠ 0) (hv : variation a b x ≠ 0) :
    0 < resultant (offset a b x) (slope a b x) := by
  have hh := gram_det (first_regular (variation_regular hv))
  rw [gram_eq a b x] at hh
  exact resultant_pos (r:=parameter a b x) (offset_last hn) (slope_last hn) (offset_ne hv) hh

end Heat.Helmholtz.Fiber
