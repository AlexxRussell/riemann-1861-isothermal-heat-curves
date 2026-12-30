module

public import Heat.Helmholtz.BiWaveGlobal

@[expose] public section

/-! On the plane perpendicular to (1,t,0) a trace-free quadratic form has two coordinates. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace MixedWave
open BiWave (Axis Fourth ray)
variable {N P Y : Point} {i j k l m : Axis}
  {R S : Axis → Point} {T U : Fourth} {t : ℝ}

def direction (t : ℝ) : Point := ![1,t,0]

def D (S : Axis → Point) (t : ℝ) :=
  (S 0 0 - S 2 2)*t^2 - (S 0 1 + S 1 0)*t + (S 1 1 - S 2 2)

def J (S : Axis → Point) (t : ℝ) := S 1 2 + S 2 1 - t*(S 0 2 + S 2 0)

def GoodLine (S : Axis → Point) (t : ℝ) := D S t ≠ 0 ∨ J S t ≠ 0

def orth (S R : Axis → Point) := ∑ i, S i ⬝ᵥ R i

def Plane (R : Axis → Point) (t : ℝ) := ∀ i, direction t ⬝ᵥ R i = 0

lemma Plane.relate (h : Plane R t) (i) : R i 0 = -t * R i 1 := by
  have he := h i
  rw [direction,dotProduct,Fin.sum_univ_three] at he
  simp only [Matrix.cons_val,one_mul,zero_mul,add_zero] at he
  rw [neg_mul]
  exact eq_neg_of_add_eq_zero_left he

structure MatrixLaw (S R : Axis → Point) : Prop where
  symm : ∀ i j, R i j = R j i
  trace : ∑ i, R i i = 0
  normal : orth S R = 0

lemma MatrixLaw.reduce (h : MatrixLaw S R) (hp : Plane R t) :
    R 2 2 = -(1+t^2)*R 1 1 := by
  have he := h.trace
  rw [Fin.sum_univ_three,hp.relate,h.symm 0 1,hp.relate 1] at he
  linear_combination he

lemma MatrixLaw.line (h : MatrixLaw S R) (hp : Plane R t) :
    D S t * R 1 1 + J S t * R 1 2 = 0 := by
  have he := h.normal
  simp only [orth,dotProduct,Fin.sum_univ_three,hp.relate,h.symm 0 1,h.symm 0 2,
    h.symm 2 1,h.reduce hp] at he
  unfold D J
  linear_combination he

end MixedWave

end Heat.Helmholtz.Rational
