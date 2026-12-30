module

public import Heat.Helmholtz.MixedWaveQuartic

@[expose] public section

/-! Four real coefficients suffice for the homogeneous fourth-order variation. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace MixedWave
open BiWave (Axis Fourth ray)
variable {N P Y : Point} {i j k l m : Axis}
  {R S : Axis → Point} {T U : Fourth} {t : ℝ}

lemma Law.project (h : Law S T) (Y : Point) : MatrixLaw S (compress Y T) := by
  let Q := collapse Y T
  have hQ := h.contract Y
  have he (i j) : compress Y T i j = ∑ k, Y k * Q k i j := by
    change (∑ k, Y k * Q i j k) = _
    apply Finset.sum_congr rfl
    intro k _
    exact congrArg (Y k * ·) (((hQ.slice i).symm j k).trans (hQ.front i k j))
  refine ⟨fun i j => ?_,?_,?_⟩
  · exact congrArg (Y ⬝ᵥ ·) (funext (hQ.front i j))
  · simp only [he]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun l _ => by rw [←Finset.mul_sum,(hQ.slice l).trace,mul_zero]
  simp only [orth,dotProduct,he,Finset.mul_sum]
  have ht (j) : ∑ k, ∑ l, S j k * (Y l * Q l j k) =
      ∑ l, ∑ k, S j k * (Y l * Q l j k) := Finset.sum_comm
  simp only [ht]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro l _
  rw [show ∑ j, ∑ k, S j k * (Y l * Q l j k) = Y l * orth S (Q l) by
    simp only [orth,dotProduct,Finset.mul_sum,mul_left_comm]]
  rw [show orth S (Q l) = 0 from (hQ.slice l).normal,mul_zero]

lemma Law.zero (h : Law S T) (hL : GoodLine S t)
    (hv : ∀ i j k, direction t ⬝ᵥ T i j k = 0) : ∀ i j k l, T i j k l = 0 :=
  fun i => (h.tail i).zero hL (hv i)

lemma Law.four (h : Law S T) (hL : GoodLine S t)
    (hp : Plane (compress (direction t) T) t)
    (hr : D S t * compress (direction t) T 1 2 -
      J S t * compress (direction t) T 1 1 = 0) :
    ∀ i j k l, T i j k l = 0 :=
  h.zero hL ((h.contract _).zero hL ((h.project _).short hp hL hr))

end MixedWave

end Heat.Helmholtz.Rational
