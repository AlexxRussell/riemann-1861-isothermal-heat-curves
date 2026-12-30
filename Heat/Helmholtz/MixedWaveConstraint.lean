module

public import Heat.Helmholtz.MixedWaveScalar

@[expose] public section

/-! A scalar matrix forces a second Gram entry to depend only on the labels. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace MixedWave
open BiWave (Axis Fourth ray)
variable {N P Y : Point} {i j k l m : Axis}
  {R S : Axis → Point} {T U : Fourth} {t : ℝ}

variable {H : Axis → Point} {w e z a : ℝ}

lemma split (h : N ⨯₃ P ≠ 0) {u v : ℝ} (he : ∀ i, u*N i + v*P i = 0) :
    u = 0 ∧ v = 0 := by
  have hf (i) (a : Fin 1) : lower N P ![v,u] i a = 0 := by
    fin_cases a
    exact he i
  exact ⟨lower_free h hf 1,lower_free h hf 0⟩

lemma constraint (h : ScalarMatrix (matrix N P H w e z))
    (hN : N ⨯₃ P ≠ 0) (hw : w ≠ 0)
    (hH : ∀ i, 2 * (H i ⬝ᵥ N) = a * N i + w * P i) :
    z ≠ 0 ∧ z*(N ⬝ᵥ P) = w*(3*a - 2*(∑ i, H i i)) + 4*e*(N ⬝ᵥ N) := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨h₁,h₂⟩ := split hN (matrix_column hc hH)
  constructor
  · intro hz
    rw [hz,zero_mul,sub_zero] at h₂
    exact mul_ne_zero hw hw h₂
  linear_combination 2 * matrix_trace hc - 3 * h₁

end MixedWave

end Heat.Helmholtz.Rational
