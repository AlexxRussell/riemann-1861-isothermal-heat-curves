module

public import Heat.Helmholtz.BiWaveCubic

@[expose] public section

/-! Double contraction of the speed equation eliminates the unknown top profile derivative. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace BiWave
open Null (germs)
open Parametric (Ends slopes SpaceAt eye Injects Budget Available)
open Module (finrank)
variable {N Y Z : Point} {i j k l m : Axis}

variable {T : Fifth}

def Forced (T : Fifth) (N U : Point) :=
  ∀ i j k l, 2 * (N ⬝ᵥ T i j k l) = U i * N j * N k * N l

lemma contraction (hs : Smooth T) (N : Point) :
    ∑ i, ∑ j, N ⬝ᵥ T i i j j = 0 := by
  have he (i j) : N ⬝ᵥ T i i j j = ∑ k, N k * T k i i j j :=
    Finset.sum_congr rfl fun k _ => congrArg (N k * ·) (by
      rw [(hs.tail i).third,(hs.tail i).second,(hs.tail i).first,hs.first])
  have hf (i : Axis) : ∑ j, ∑ k, N k * T k i i j j = ∑ k, ∑ j, N k * T k i i j j :=
    Finset.sum_comm
  simp only [he,hf]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro k _
  simp only [←Finset.mul_sum]
  rw [show ∑ i, ∑ j, T k i i j j = 0 from hs.trace k,mul_zero]

variable {U : Point}

lemma Forced.perp (h : Forced T N U) (hs : Smooth T) (hn : N ≠ 0) : U ⬝ᵥ N = 0 := by
  have he : 2 * (∑ i, ∑ j, N ⬝ᵥ T i i j j) = (U ⬝ᵥ N) * (N ⬝ᵥ N) := by
    rw [dotProduct,dotProduct,Finset.sum_mul]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact (h i i j j).trans (mul_assoc _ _ _)
  rw [contraction hs, mul_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_right (mt dotProduct_self_eq_zero.mp hn)

end BiWave

end Heat.Helmholtz.Rational
