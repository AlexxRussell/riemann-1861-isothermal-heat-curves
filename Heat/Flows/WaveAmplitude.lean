module

public import Heat.Flows.WaveDual

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Frequencies
open Snapshot Heat.Helmholtz FiniteHeat Fixed EqualMetric Polynomial

variable {B : Set Point} {I : Set ℝ} {a b f : Scalar} {x y d w : Point}
    {E : Point → Point → Prop} {ho : IsOpen B} {μ : ℝ}

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {L : Submodule ℤ V} {ι : Type*} [Fintype ι]

def amplitude (y v : ι → V) (k : dual L) :=
  ∑ i, (k.val (v i) : ℂ) * phase (k.val (y i))

/-- A nonzero velocity at an isolated orbit point cannot disappear in
every averaged Fourier mode. -/
theorem audible [DiscreteTopology L] (y v : ι → V) (i : ι)
    (hv : v i ≠ 0) (hy : ∀ j, j ≠ i → y i - y j ∉ L) :
    ∃ k : dual L, amplitude y v k ≠ 0 := by
  classical
  by_contra! hh
  let χ : ι → dual L → ℂ := fun j k => phase (k.val (y j))
  let A : ι → dual L → ℂ := fun j k => k.val (v j)
  have hc (j) (k u : dual L) : χ j (k+u) = χ j k * χ j u := phase_add _ _
  have hn (k : dual L) : χ i k ≠ 0 := Complex.exp_ne_zero _
  have hs (j) (hj : j ∈ Finset.univ.erase i) : ∃ u, χ i u ≠ χ j u :=
    detect_position (hy j (Finset.mem_erase.mp hj).1)
  have ha (j) (k u : dual L) : A j (k+u) = A j k + A j u := Complex.ofReal_add _ _
  obtain ⟨k,hk⟩ := detect_vector (L := L) hv
  apply hk
  apply Complex.ofReal_injective
  rw [Complex.ofReal_zero]
  apply independence i _ (Finset.notMem_erase _ _) χ hc hn hs A (fun _ => 0) ha _ k
  intro u
  rw [Finset.insert_erase (Finset.mem_univ _)]
  simp only [add_zero]
  exact hh u

omit [FiniteDimensional ℝ V] in
theorem unbounded (y v : ι → V) (k : dual L) (hk : amplitude y v k ≠ 0) :
    ∃ᶠ n : ℕ in atTop, amplitude y v (n • k) ≠ 0 := by
  by_contra he
  have hz : ∀ᶠ n : ℕ in atTop, amplitude y v (n • k) = 0 := by
    simpa [Filter.Frequently] using he
  let z (i : ι) := phase (k.val (y i))
  let c (i : ι) := (k.val (v i) : ℂ)
  have ht : ∀ᶠ n : ℕ in atTop, ∑ i, c i * z i ^ n = 0 := by
    filter_upwards [hz,eventually_gt_atTop 0] with n h hn
    apply mul_left_cancel₀ (by exact_mod_cast hn.ne' : (n:ℂ) ≠ 0)
    rw [mul_zero,←h,amplitude,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change (n:ℂ)*(c i*z i^n) =
      ((n • k.val (v i) : ℝ) : ℂ)*phase (n • k.val (y i))
    rw [nsmul_eq_mul,nsmul_eq_mul,phase_nat,Complex.ofReal_mul,Complex.ofReal_natCast,mul_assoc]
  have ht' := from_tail _ z c (fun _ => Complex.exp_ne_zero _) ht 1
  simp only [pow_one] at ht'
  exact hk ht'

end Frequencies
end Heat.Flows
