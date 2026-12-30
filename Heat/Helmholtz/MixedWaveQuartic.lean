module

public import Heat.Helmholtz.MixedWaveCubic

@[expose] public section

/-! Two contractions with the chosen line determine the entire fourth tensor. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace MixedWave
open BiWave (Axis Fourth ray)
variable {N P Y : Point} {i j k l m : Axis}
  {R S : Axis → Point} {T U : Fourth} {t : ℝ}

structure Law (S : Axis → Point) (T : Fourth) : Prop where
  symm : T.Symmetric
  slice : ∀ i j, MatrixLaw S (T i j)

def collapse (Y : Point) (T : Fourth) : Cubic :=
  fun i j k => Y ⬝ᵥ T i j k

def compress (Y : Point) (T : Fourth) : Axis → Point :=
  fun j k => Y ⬝ᵥ collapse Y T j k

lemma Law.tail (h : Law S T) (i) : CubicLaw S (T i) :=
  ⟨h.symm.second i,h.slice i⟩

lemma Law.contract (h : Law S T) (Y : Point) : CubicLaw S (collapse Y T) := by
  have he (i j k) : collapse Y T i j k = ∑ l, Y l * T i l j k := by
    rw [collapse,dotProduct]
    apply Finset.sum_congr rfl
    intro l _
    rw [h.symm.third i j k l,h.symm.second i j l k]
  refine ⟨fun i j k => ?_,fun i => ⟨fun j k => ?_,?_,?_⟩⟩
  · exact congrArg (Y ⬝ᵥ ·) (funext (h.symm.first i j k))
  · exact congrArg (Y ⬝ᵥ ·) (funext (h.symm.second i j k))
  · simp only [he]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun l _ => by rw [←Finset.mul_sum,(h.slice i l).trace,mul_zero]
  simp only [orth,dotProduct,he,Finset.mul_sum]
  have ht (j) : ∑ k, ∑ l, S j k * (Y l * T i l j k) =
      ∑ l, ∑ k, S j k * (Y l * T i l j k) := Finset.sum_comm
  simp only [ht]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro l _
  rw [show ∑ j, ∑ k, S j k * (Y l * T i l j k) = Y l * orth S (T i l) by
    simp only [orth,dotProduct,Finset.mul_sum,mul_left_comm]]
  rw [(h.slice i l).normal,mul_zero]

end MixedWave

end Heat.Helmholtz.Rational
