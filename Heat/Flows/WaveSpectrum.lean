module

public import Heat.Flows.WaveResidual

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Frequencies
open Snapshot Heat.Helmholtz FiniteHeat Fixed EqualMetric Polynomial

variable {B : Set Point} {I : Set ℝ} {a b f : Scalar} {x y d w : Point}
    {E : Point → Point → Prop} {ho : IsOpen B} {μ : ℝ}

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {L : Submodule ℤ V} {ι : Type*} [Fintype ι]

namespace Images
variable (S : Images B E ι L) (k : dual L)
open Heat.Weighted

def wave (x : Point) := ∑ j, phase (k.val (S.position x j))

lemma spectral (i : ι) (h : S.wave k x ≠ 0) (he : S.energy k i ≠ 0) :
    S.energy k i ∈ spectrumAt B E x := by
  refine ⟨he,?_⟩
  by_cases hs : S.average k sin x = 0
  · refine ⟨_,S.eigen_average k cosine_mode i,S.basic k cos_add_int_mul_two_pi,?_⟩
    intro hc
    apply h
    apply Complex.ext
    · rw [wave,Complex.re_sum,Complex.zero_re,←hc,average]
      exact Finset.sum_congr rfl fun j _ => by
        rw [phase,Complex.exp_ofReal_mul_I_re,angle_eq]
    rw [wave,Complex.im_sum,Complex.zero_im,←hs,average]
    exact Finset.sum_congr rfl fun j _ => by
      rw [phase,Complex.exp_ofReal_mul_I_im,angle_eq]
  exact ⟨_,S.eigen_average k sine_mode i,S.basic k sin_add_int_mul_two_pi,hs⟩

lemma recurrent (i : ι) (x : Point) : ∃ᶠ n : ℕ in atTop, S.wave (n • k) x ≠ 0 := by
  by_contra he
  have hz : ∀ᶠ n : ℕ in atTop, S.wave (n • k) x = 0 := by
    simpa [Filter.Frequently] using he
  let z (j : ι) := phase (k.val (S.position x j))
  have ht : ∀ᶠ n : ℕ in atTop, ∑ j, (1:ℂ) * z j ^ n = 0 := by
    filter_upwards [hz] with n hn
    rw [←hn,wave]
    refine Finset.sum_congr rfl fun j _ => ?_
    change (1:ℂ) * z j ^ n = phase (n • k.val (S.position x j))
    rw [one_mul,nsmul_eq_mul,phase_nat]
  have hp := from_tail _ z _ (fun _ => Complex.exp_ne_zero _) ht 0
  have : Nonempty ι := ⟨i⟩
  simp [Fintype.card_ne_zero] at hp

/-- Coincident images may destroy observability at a given point.
The value of the zeroth harmonic guarantees that arbitrarily high
harmonics still give nontrivial modes. -/
theorem infinite [FiniteDimensional ℝ V] [DiscreteTopology L] (i : ι)
    (hd : S.lin i d ≠ 0) (x : Point) : (spectrumAt B E x).Infinite := by
  obtain ⟨u,hu⟩ := detect_vector (L := L) hd
  have he : S.energy u i ≠ 0 := by
    rw [energy,ne_eq,neg_eq_zero,dotProduct_self_eq_zero]
    exact fun hz => hu (by rw [←waveVector_dot,hz,zero_dotProduct])
  intro hf
  obtain ⟨N,hN⟩ := (hf.preimage (S.energy_injective u i he).injOn).bddAbove
  obtain ⟨n,hw,hn⟩ := ((S.recurrent u i x).and_eventually (eventually_gt_atTop N)).exists
  apply (not_le.mpr hn)
  apply hN
  apply S.spectral _ i hw
  rw [energy_nat]
  exact mul_ne_zero (by have := Nat.zero_lt_of_lt hn; positivity) he

end Images
end Frequencies
end Heat.Flows
