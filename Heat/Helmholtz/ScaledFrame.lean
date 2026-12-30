module

public import Heat.Helmholtz.BasicScalar
public import Heat.Helmholtz.Curvature

@[expose] public section

/-! An orthogonal frame with horizontal squared length s and unit
vertical vector. Components and traces are kept in the scaled frame. -/

noncomputable section
namespace Heat.Helmholtz.Fiber
open Flows Real Matrix Set Filter MeasureTheory
open scoped Topology ContDiff


structure Scaled (X Y V : Point) (s : ℝ) : Prop where
  pos : 0 < s
  xx : X ⬝ᵥ X = s
  yy : Y ⬝ᵥ Y = s
  vv : V ⬝ᵥ V = 1
  xy : X ⬝ᵥ Y = 0
  xv : X ⬝ᵥ V = 0
  yv : Y ⬝ᵥ V = 0
  orientation : V ⬝ᵥ (X ⨯₃ Y) ≠ 0

def blend (X Y V : Point) (a b c : ℝ) := a • X + b • Y + c • V

namespace Scaled

variable {X Y V : Point} {s : ℝ} (h : Scaled X Y V s)

include h

lemma ne : s ≠ 0 := h.pos.ne'
lemma yx : Y ⬝ᵥ X = 0 := (dotProduct_comm _ _).trans h.xy
lemma vx : V ⬝ᵥ X = 0 := (dotProduct_comm _ _).trans h.xv
lemma vy : V ⬝ᵥ Y = 0 := (dotProduct_comm _ _).trans h.yv

lemma identify {z : Point} {a b c : ℝ} (hx : z ⬝ᵥ X = s*a) (hy : z ⬝ᵥ Y = s*b)
    (hv : z ⬝ᵥ V = c) : z = blend X Y V a b c := by
  apply sub_eq_zero.mp
  apply perpendicular_triple h.orientation <;>
    simp only [blend,dotProduct_sub,dotProduct_add,dotProduct_smul,h.xx,h.yy,h.vv,h.xy,h.xv,
      h.yv,h.vx,h.vy,h.yx,smul_eq_mul,dotProduct_comm _ z,hx,hy,hv] <;> ring

lemma split (z : Point) :
    z = blend X Y V ((z ⬝ᵥ X)/s) ((z ⬝ᵥ Y)/s) (z ⬝ᵥ V) := by
  exact h.identify (mul_div_cancel₀ _ h.ne).symm (mul_div_cancel₀ _ h.ne).symm rfl

lemma dot (a b c d e f : ℝ) :
    blend X Y V a b c ⬝ᵥ blend X Y V d e f = s*(a*d+b*e)+c*f := by
  simp only [blend,dotProduct_add,add_dotProduct,dotProduct_smul,smul_dotProduct,h.xx,h.yy,
    h.vv,h.xy,h.xv,h.yv,h.vx,h.vy,h.yx,smul_eq_mul]
  ring

lemma action (L : Point →ₗ[ℝ] Point) (z : Point) :
    L z = blend (L X) (L Y) (L V) ((z ⬝ᵥ X)/s) ((z ⬝ᵥ Y)/s) (z ⬝ᵥ V) := by
  calc
    L z = _ := congrArg L (h.split z)
    _ = _ := by simp only [blend,map_add,map_smul]

lemma trace (L : Point →ₗ[ℝ] Point) :
    s*(L (axis 0) 0 + L (axis 1) 1 + L (axis 2) 2) =
      L X ⬝ᵥ X + L Y ⬝ᵥ Y + s*(L V ⬝ᵥ V) := by
  rw [h.action L (axis 0),h.action L (axis 1),h.action L (axis 2)]
  simp only [blend,Pi.add_apply,Pi.smul_apply,smul_eq_mul,dotProduct_comm (axis _),dot_axis]
  simp only [dot₃]
  have hs := h.ne
  field_simp
  ring

end Scaled

end Heat.Helmholtz.Fiber
