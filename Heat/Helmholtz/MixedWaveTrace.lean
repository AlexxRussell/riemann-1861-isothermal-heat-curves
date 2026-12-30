module

public import Heat.Helmholtz.MixedWaveRead

@[expose] public section

/-! Trace identities coupling the two fourth-order arrays. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace MixedWave
open BiWave (Axis Fourth ray)
variable {N P Y : Point} {i j k l m : Axis}
  {R S : Axis → Point} {T U : Fourth} {t : ℝ}

variable {u : Fin 5 → ℝ}

lemma quartic_trace (N P : Point) (u : Fin 5 → ℝ) (i j) :
    ∑ k, four N P u i j k k =
      two N P u i j 2 * (N ⬝ᵥ N) + 2*two N P u i j 1 * (N ⬝ᵥ P) +
        two N P u i j 0 * (P ⬝ᵥ P) := by
  simp only [dotProduct,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  let b := two N P u i j
  change (b 2 * N k + b 1 * P k) * N k + (b 1 * N k + b 0 * P k) * P k =
    b 2 * _ + 2 * b 1 * _ + b 0 * _
  ring

lemma harmonic_trace (hs : T.Symmetric) (ht : ∀ i j, ∑ k, T i j k k = 0) (S) :
    ∑ i, orth S (T i i) = 0 := by
  have he (i) : orth S (T i i) = ∑ j, ∑ k, S j k * T j k i i := by
    simp only [orth,dotProduct]
    apply Finset.sum_congr rfl
    intro j _
    exact Finset.sum_congr rfl fun k _ => by rw [hs.swap i i j k]
  simp only [he]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun j _ => by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun k _ => by rw [←Finset.mul_sum,ht,mul_zero]

structure Coupled (N P : Point) (S : Axis → Point) (w : ℝ)
    (T : Fourth) (u : Fin 5 → ℝ) : Prop where
  ne : w ≠ 0
  symm : T.Symmetric
  harmonic : ∀ i j, ∑ k, T i j k k = 0
  identity : ∀ i j, 4 * orth S (T i j) = w * ∑ k, four N P u i j k k

variable {w : ℝ}

lemma Coupled.double (h : Coupled N P S w T u) : (four N P u).Double := by
  apply mul_left_cancel₀ h.ne
  rw [mul_zero,Finset.mul_sum]
  simp only [←h.identity,←Finset.mul_sum,harmonic_trace h.symm h.harmonic,mul_zero]

lemma Coupled.law (h : Coupled N P S w T u) (he : u = 0) : Law S T := by
  refine ⟨h.symm,fun i j => ⟨h.symm.third i j,h.harmonic i j,?_⟩⟩
  simpa [he,four,three,two,one,lower] using h.identity i j

end MixedWave

end Heat.Helmholtz.Rational
