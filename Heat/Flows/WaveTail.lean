module

public import Heat.Flows.PlanePeriods
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Frequencies
open Snapshot Heat.Helmholtz FiniteHeat Fixed EqualMetric Polynomial

variable {B : Set Point} {I : Set ℝ} {a b f : Scalar} {x y d w : Point}
    {E : Point → Point → Prop} {ho : IsOpen B} {μ : ℝ}

/-- A finite exponential sum with nonzero bases is determined by
any tail, including when some bases coincide. -/
theorem from_tail {ι : Type*} (s : Finset ι) (z c : ι → ℂ) (hz : ∀ i, z i ≠ 0)
    (ht : ∀ᶠ n : ℕ in atTop, ∑ i ∈ s, c i * z i ^ n = 0) :
    ∀ n : ℕ, ∑ i ∈ s, c i * z i ^ n = 0 := by
  classical
  induction s using Finset.induction_on generalizing c with
  | empty => simp
  | @insert j s hj ih =>
    let S := fun n : ℕ => ∑ i ∈ insert j s, c i * z i ^ n
    let b := fun i => c i * (z i - z j)
    have hs (n : ℕ) : ∑ i ∈ s, b i * z i ^ n = S (n+1) - z j * S n := by
      unfold S
      rw [Finset.mul_sum,←Finset.sum_sub_distrib,Finset.sum_insert hj,
        pow_succ,show c j * (z j ^ n * z j) - z j * (c j * z j ^ n) = 0 by ring,zero_add]
      exact Finset.sum_congr rfl (fun i _ => by unfold b; rw [pow_succ]; ring)
    obtain ⟨N,hN⟩ := eventually_atTop.1 ht
    have hb : ∀ᶠ n : ℕ in atTop, ∑ i ∈ s, b i * z i ^ n = 0 := by
      filter_upwards [eventually_ge_atTop N] with n hn
      rw [hs]
      have hn₁ : S (n+1) = 0 := hN _ (by omega)
      have hn₂ : S n = 0 := hN n hn
      rw [hn₁,hn₂,mul_zero,sub_zero]
    have back (n : ℕ) (hn : S (n+1) = 0) : S n = 0 := by
      have he := ih b hb n
      rw [hs,hn,zero_sub,neg_eq_zero] at he
      exact (mul_eq_zero.mp he).resolve_left (hz _)
    intro n
    have h₀ (m : ℕ) : S (n+m) = 0 → S n = 0 := by
      induction m with
      | zero => exact id
      | succ m hm => exact fun h => hm (back (n+m) h)
    exact h₀ N (hN _ (by omega))

def phase (t : ℝ) : ℂ := Complex.exp (t * Complex.I)

lemma phase_add (s t : ℝ) : phase (s+t) = phase s * phase t := by
  rw [phase,Complex.ofReal_add,add_mul,Complex.exp_add]
  rfl

lemma phase_nat (n : ℕ) (s : ℝ) : phase (n*s) = phase s ^ n := by
  rw [phase,Complex.ofReal_mul,Complex.ofReal_natCast,mul_assoc,Complex.exp_natCast_mul]
  rfl

lemma phase_eq {s t : ℝ} (he : phase s = phase t) : ∃ n : ℤ, s-t = n*(2*π) := by
  have hh : phase (s-t) = 1 := by
    rw [phase,Complex.ofReal_sub,sub_mul,Complex.exp_sub]
    exact (div_eq_one_iff_eq (Complex.exp_ne_zero _)).mpr he
  obtain ⟨n,hn⟩ := Complex.exp_eq_one_iff.mp hh
  refine ⟨n,?_⟩
  have hm := congrArg Complex.im hn
  simpa [Complex.mul_im,Complex.mul_re] using hm

end Frequencies
end Heat.Flows
