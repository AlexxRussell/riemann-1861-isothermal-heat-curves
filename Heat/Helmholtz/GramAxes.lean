module

public import Heat.Helmholtz.Labels
public import Heat.Helmholtz.Depends

@[expose] public section

/-! Gram orthogonalization of the two gradients, with its exact
action on the two labels and the resulting homogeneous frame. -/

noncomputable section
namespace Heat.Helmholtz.Fiber
open Flows Real Matrix Set Filter MeasureTheory
open scoped Topology ContDiff


lemma determinant {A B : Point} (hr : A ⨯₃ B ≠ 0) :
    0 < (A ⬝ᵥ A)*(B ⬝ᵥ B) - (A ⬝ᵥ B)^2 := by
  have he := dot_pos hr
  rwa [cross_dot_cross,dotProduct_comm B A,← sq] at he

lemma regular_positive {A B : Point} (hr : A ⨯₃ B ≠ 0) : 0 < A ⬝ᵥ A :=
  dot_pos (fun h => hr (by rw [h,map_zero,LinearMap.zero_apply]))

structure Axes (A B : Point) (s u v : ℝ) : Prop where
  pos : 0 < s
  ne : v ≠ 0
  aa : s*(A ⬝ᵥ A) = 1
  ab : s*(A ⬝ᵥ B) = u
  bb : s*(B ⬝ᵥ B) = u^2+v^2

namespace Axes

variable {A B : Point} {s u v : ℝ}

def X (A : Point) (s : ℝ) := s • A
def Y (A B : Point) (s u v : ℝ) := (s/v) • (B-u • A)
def V (A B : Point) (s v : ℝ) := (s/v) • (A ⨯₃ B)

lemma xa (h : Axes A B s u v) : A ⬝ᵥ X A s = 1 := by
  rw [X,dotProduct_smul,smul_eq_mul,h.aa]

lemma xb (h : Axes A B s u v) : B ⬝ᵥ X A s = u := by
  rw [X,dotProduct_smul,smul_eq_mul,dotProduct_comm B A,h.ab]

lemma ya (h : Axes A B s u v) : A ⬝ᵥ Y A B s u v = 0 := by
  simp only [Y,dotProduct_smul,dotProduct_sub,smul_eq_mul,div_mul_eq_mul_div,mul_sub,
    h.ab,mul_left_comm s u,h.aa,mul_one,sub_self]

lemma yb (h : Axes A B s u v) : B ⬝ᵥ Y A B s u v = v := by
  simp only [Y,dotProduct_smul,dotProduct_sub,dotProduct_comm B A,smul_eq_mul,
    div_mul_eq_mul_div,mul_sub,h.bb,mul_left_comm s u,h.ab]
  rw [← sub_div]
  apply (div_eq_iff h.ne).mpr
  ring

lemma va (A B : Point) (s v : ℝ) : A ⬝ᵥ V A B s v = 0 := by
  rw [V,dotProduct_smul,dot_self_cross,smul_zero]

lemma vb (A B : Point) (s v : ℝ) : B ⬝ᵥ V A B s v = 0 := by
  rw [V,dotProduct_smul,dot_cross_self,smul_zero]

lemma vv (h : Axes A B s u v) : V A B s v ⬝ᵥ V A B s v = 1 := by
  rw [V,smul_dotProduct,dotProduct_smul,cross_dot_cross,dotProduct_comm B A,
    smul_eq_mul,smul_eq_mul]
  have hn := h.ne
  field_simp
  linear_combination s*(B ⬝ᵥ B)*h.aa + h.bb - (s*(A ⬝ᵥ B)+u)*h.ab

lemma cross (A B : Point) (s u v : ℝ) : X A s ⨯₃ Y A B s u v = s • V A B s v := by
  simp only [X,Y,V,map_smul,LinearMap.smul_apply,map_sub,cross_self,
    smul_zero,sub_zero]
  exact smul_comm _ _ _

lemma frame (h : Axes A B s u v) : Scaled (X A s) (Y A B s u v) (V A B s v) s := by
  refine ⟨h.pos,?_,?_,h.vv,?_,?_,?_,?_⟩
  · exact (smul_dotProduct s A (X A s)).trans (by rw [h.xa,smul_eq_mul,mul_one])
  · change ((s/v) • (B-u • A)) ⬝ᵥ Y A B s u v = s
    rw [smul_dotProduct,sub_dotProduct,smul_dotProduct,h.ya,h.yb,smul_zero,sub_zero,
      smul_eq_mul,div_mul_cancel₀ _ h.ne]
  · exact (smul_dotProduct s A (Y A B s u v)).trans (by rw [h.ya,smul_zero])
  · rw [X,smul_dotProduct,va,smul_zero]
  · rw [Y,smul_dotProduct,sub_dotProduct,smul_dotProduct,va,vb,smul_zero,
      sub_zero,smul_zero]
  · rw [cross,dotProduct_smul,h.vv,smul_eq_mul,mul_one]
    exact h.pos.ne'

end Axes

end Heat.Helmholtz.Fiber
