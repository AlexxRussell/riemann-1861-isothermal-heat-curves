module

public import Heat.Helmholtz.WideWaveConic

@[expose] public section

/-! The null cone detects every nonzero real linear form. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace WideWave
open Null (germs)
open Line (evaluate vanish)
open Conic (RingC form_add form_zero form_C form_X deg_mul)
open Module (finrank)
open Polynomial
open scoped Polynomial
variable {p : Point} {P Q K : RingC} {u v : germs p} {n : ℕ}
open scoped Line
open Conic (coord coord_degree spot direction spot_mul Direction Isotropic alongC ray)
open Complex (I)
variable {A B V : Fin 3 → germs p} {u₀ v₀ : Point}
variable {a b c : Scalar} {B₀ : Set Point} {μ ν σ r : ℝ}
open Line (pack)

def point (A : Fin 3 → germs p) : Point := evaluate p ∘ A

lemma linear_nonzero (ha : point A ≠ 0) : linear A ≠ 0 := by
  intro h
  have hz (z : ℂ) : alongC (direction (some z)) 0 A = 0 := by
    rw [←spot_linear,h,map_zero]
  have h₁ := hz 0
  have h₂ := hz 1
  rw [Conic.direction_some] at h₁ h₂
  simp only [alongC,Conic.J,Line.ev,Fin.sum_univ_three,Matrix.cons_val] at h₁ h₂
  have h₀ := congrArg Complex.re h₁
  have h₃ := congrArg Complex.im h₁
  have h₄ := congrArg Complex.re h₂
  norm_num [Complex.mul_re,Complex.mul_im] at h₀ h₃ h₄
  apply ha
  ext i
  fin_cases i
  · exact h₀
  · exact h₃
  exact h₄

lemma at_minor (ha : AnalyticAt ℝ a p) (hb : AnalyticAt ℝ b p) :
    Ray.minor (Null.atPoint ha) (Null.atPoint hb) = pack (anaWedge ha hb) := by
  rw [Ray.minor,Singular.along_at,Singular.second_at,Line.cross_pack]
  rfl

lemma point_dir (ha : AnalyticAt ℝ a p) (hb : AnalyticAt ℝ b p) :
    point (Singular.direction (Null.atPoint ha) (Null.atPoint hb)) = tangent a b p := by
  rw [Singular.direction,Line.grad_at,Line.grad_at,Line.cross_pack]
  rfl

lemma clear_of_cubic (ha : AnalyticAt ℝ a p) (hb : AnalyticAt ℝ b p)
    (hr : regular a b p)
    (hc : cubic (first (Null.atPoint ha) (Null.atPoint hb))
      (second (Null.atPoint ha) (Null.atPoint hb)) ≠ 0) :
    Clear (Null.atPoint ha) (Null.atPoint hb) := by
  rw [Clear,table,matrix_det]
  exact mul_ne_zero (pow_ne_zero _ (linear_nonzero ((point_dir ha hb).symm ▸ hr))) hc

end WideWave

end Heat.Helmholtz.Rational
