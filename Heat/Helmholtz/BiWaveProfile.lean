module

public import Heat.Helmholtz.BiWaveForced

@[expose] public section

/-! The full leading tensor is tangential to the level plane and all profile variations vanish. -/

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

variable {U : Point}

lemma Forced.symmetric (h : Forced T N U) (hs : Smooth T) (hn : N ≠ 0) (i j : Axis) :
    U i * N j = U j * N i := by
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hn
  have hk' : N k ≠ 0 := hk
  apply mul_right_cancel₀ hk'
  apply mul_right_cancel₀ hk'
  rw [←h,←h,show T i j k k = T j i k k from funext (hs.first i j k k)]

lemma Forced.profile (h : Forced T N U) (hs : Smooth T) (hn : N ≠ 0) : U = 0 := by
  funext i
  have he : U i * (N ⬝ᵥ N) = (U ⬝ᵥ N) * N i := by
    rw [dotProduct,dotProduct,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [←mul_assoc,h.symmetric hs hn]
    ring
  rw [h.perp hs hn,zero_mul] at he
  exact (mul_eq_zero.mp he).resolve_right (mt dotProduct_self_eq_zero.mp hn)

lemma Forced.flat (h : Forced T N U) (hs : Smooth T) (hn : N ≠ 0) : Flat T N := by
  have hu := h.profile hs hn
  subst U
  intro i j k l
  simpa using h i j k l

end BiWave

end Heat.Helmholtz.Rational
