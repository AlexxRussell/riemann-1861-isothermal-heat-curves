module

public import Heat.Flows.WaveResponse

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

omit [Fintype ι] in
lemma energy_nat (i : ι) (n : ℕ) :
    S.energy (n • k) i = (n:ℝ)^2 * S.energy k i := by
  have hh : waveVector (S.lin i) (n • k).val = (n:ℝ) • waveVector (S.lin i) k.val := by
    apply dotProduct_eq
    intro z
    rw [waveVector_dot,smul_dotProduct,smul_eq_mul,waveVector_dot]
    exact nsmul_eq_mul _ _
  unfold energy
  rw [hh,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  ring

omit [Fintype ι] in
lemma energy_injective (i : ι) (hne : S.energy k i ≠ 0) :
    Function.Injective (fun n : ℕ => S.energy (n • k) i) := by
  intro m n he
  simp only [energy_nat] at he
  have hh := mul_right_cancel₀ hne he
  exact_mod_cast (sq_eq_sq₀ (Nat.cast_nonneg m) (Nat.cast_nonneg n)).mp hh

lemma energy_ne (i : ι) (h : amplitude (S.position x) (S.velocity d) k ≠ 0) :
    S.energy k i ≠ 0 := by
  intro he
  rw [energy,neg_eq_zero] at he
  apply h
  refine Finset.sum_eq_zero fun j _ => ?_
  have hj := dotProduct_self_eq_zero.mp ((S.common k.val j i).trans he)
  rw [velocity,←waveVector_dot,hj,zero_dotProduct,Complex.ofReal_zero,zero_mul]

/-- In each direction for which one Fourier amplitude is nonzero,
the time trace space has infinite dimension. -/
theorem rank_of_amplitude (i : ι) (ho : IsOpen B) (hx : x ∈ B) (hi : IsOpen I)
    (ht : I.Nonempty) (h : amplitude (S.position x) (S.velocity d) k ≠ 0) :
    ¬ FiniteDimensional ℝ (traces B E I x d) := by
  intro hf
  have hf' := (finite_spectrum ho hi ht hx hf).preimage
    (S.energy_injective k i (S.energy_ne k i h)).injOn
  obtain ⟨N,hN⟩ := hf'.bddAbove
  obtain ⟨n,hamp,hn⟩ := ((unbounded _ _ _ h).and_eventually (eventually_gt_atTop N)).exists
  exact (not_le.mpr hn) (hN (show n ∈ _ from S.visible_of_amplitude (n • k) i hamp))

/-- At a point with a free image modulo the period group, every
direction transverse to that image has infinite observation rank. -/
theorem rank [FiniteDimensional ℝ V] [DiscreteTopology L] (i : ι)
    (ho : IsOpen B) (hx : x ∈ B) (hi : IsOpen I) (ht : I.Nonempty)
    (hd : S.lin i d ≠ 0)
    (hy : ∀ j, j ≠ i → S.position x i - S.position x j ∉ L) :
    ¬ FiniteDimensional ℝ (traces B E I x d) := by
  obtain ⟨u,hu⟩ := audible (L := L) (S.position x) (S.velocity d) i hd hy
  exact S.rank_of_amplitude u i ho hx hi ht hu

end Images
end Frequencies
end Heat.Flows
