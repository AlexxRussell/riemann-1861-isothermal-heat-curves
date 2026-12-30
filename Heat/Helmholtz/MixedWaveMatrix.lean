module

public import Heat.Helmholtz.MixedWaveLabels

@[expose] public section

/-! The symmetric coefficient of the fourth derivatives of the sheared mode. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace MixedWave
open BiWave (Axis Fourth ray)
variable {N P Y : Point} {i j k l m : Axis}
  {R S : Axis → Point} {T U : Fourth} {t : ℝ}

variable {H A : Axis → Point} {w e z : ℝ} {L : Point}

def matrix (N P : Point) (H : Axis → Point) (w e z : ℝ) (k l : Axis) :=
  w * H k l + e * N k * N l - (z/2)*(N k * P l + P k * N l)

lemma matrix_symm (h : ∀ i j, H i j = H j i) (i j) :
    matrix N P H w e z i j = matrix N P H w e z j i := by
  rw [matrix,matrix,h i j]
  ring

lemma fold (ha : ∀ k l, A k l = A l k) :
    ∑ k, ∑ l, N k * P l * A k l = ∑ k, ∑ l, P k * N l * A k l := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  rw [ha l k,mul_comm (N l)]

lemma lift (h : ∀ k, w * L k = 2 * (N ⬝ᵥ A k)) (Y : Point) :
    w * (Y ⬝ᵥ L) = 2 * ∑ k, ∑ l, Y k * N l * A k l := by
  simp only [dotProduct,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_left_comm,h,mul_left_comm _ 2,dotProduct,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  ring

lemma matrix_expand (N P : Point) (H A : Axis → Point) (w e z : ℝ) :
    orth (matrix N P H w e z) A =
      w * orth H A + e * (∑ k, ∑ l, N k * N l * A k l) -
        (z/2)*((∑ k, ∑ l, N k * P l * A k l) + (∑ k, ∑ l, P k * N l * A k l)) := by
  simp only [orth,dotProduct,matrix,Finset.mul_sum,←Finset.sum_add_distrib,
    ←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

lemma matrix_pair (ha : ∀ k l, A k l = A l k)
    (h : ∀ k, w * L k = 2 * (N ⬝ᵥ A k)) :
    4 * orth (matrix N P H w e z) A =
      w * (4 * orth H A + 2 * e * (N ⬝ᵥ L) - 2 * z * (P ⬝ᵥ L)) := by
  rw [matrix_expand,fold (N:=N) (P:=P) ha]
  linear_combination -2 * e * (lift h N) + 2 * z * (lift h P)

end MixedWave

end Heat.Helmholtz.Rational
