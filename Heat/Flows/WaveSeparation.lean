module

public import Heat.Flows.WaveTail

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Frequencies
open Snapshot Heat.Helmholtz FiniteHeat Fixed EqualMetric Polynomial

variable {B : Set Point} {I : Set ℝ} {a b f : Scalar} {x y d w : Point}
    {E : Point → Point → Prop} {ho : IsOpen B} {μ : ℝ}

section Differences
variable {ι K : Type*} [AddCommGroup K]

lemma twice (q r a b c : ℂ) :
    (q-r)^2*a + ((q-r)^2*b + 2*q*(q-r)*c) =
      (a+c+c+b)*q*q - 2*r*((a+c+b)*q) + r^2*(a+b) := by ring

/-- A second forward difference kills an affine polynomial times its
chosen character. It multiplies the other linear terms by squares. -/
theorem independence [DecidableEq ι] (i : ι) (s : Finset ι) (hi : i ∉ s)
    (χ : ι → K → ℂ) (hc : ∀ j k u, χ j (k+u) = χ j k * χ j u)
    (hn : ∀ k, χ i k ≠ 0) (hs : ∀ j ∈ s, ∃ u, χ i u ≠ χ j u)
    (A : ι → K → ℂ) (b : ι → ℂ) (ha : ∀ j k u, A j (k+u) = A j k + A j u)
    (hz : ∀ k, ∑ j ∈ insert i s, (A j k + b j) * χ j k = 0) :
    ∀ k, A i k = 0 := by
  induction s using Finset.induction_on generalizing A b with
  | empty =>
    have hz' (k) : A i k + b i = 0 := by
      have h := hz k
      simp at h
      exact h.resolve_right (hn k)
    have h₀ : A i 0 = 0 := by simpa using (ha i 0 0).symm
    intro k
    linear_combination hz' k - hz' 0 + h₀
  | @insert j s hj ih =>
    have hij : i ≠ j := fun he => hi (he ▸ Finset.mem_insert_self _ _)
    have hi' : i ∉ s := fun he => hi (Finset.mem_insert_of_mem he)
    obtain ⟨u,hu⟩ := hs j (Finset.mem_insert_self _ _)
    let r := χ j u
    let A' := fun l k => (χ l u - r)^2 * A l k
    let b' := fun l => (χ l u - r)^2 * b l + 2*χ l u*(χ l u-r)*A l u
    have ha' (l k v) : A' l (k+v) = A' l k + A' l v := by
      simp only [A',ha,mul_add]
    have hz' (k) : ∑ l ∈ insert i s, (A' l k + b' l) * χ l k = 0 := by
      have he : (∑ l ∈ insert i (insert j s), (A' l k + b' l) * χ l k) =
          (∑ l ∈ insert i (insert j s), (A l (k+u+u) + b l) * χ l (k+u+u)) -
          2*r*(∑ l ∈ insert i (insert j s), (A l (k+u) + b l) * χ l (k+u)) +
          r^2*(∑ l ∈ insert i (insert j s), (A l k + b l) * χ l k) := by
        rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro l _
        simp only [A',b',ha,hc,twice]
        ring
      rw [hz,hz,hz,mul_zero,mul_zero,sub_zero,add_zero,Finset.insert_comm,
        Finset.sum_insert (by simp [hij.symm,hj] : j ∉ insert i s)] at he
      simpa only [show A' j k = 0 by simp [A',r],show b' j = 0 by simp [b',r],
        zero_add,zero_mul] using he
    intro k
    have he := ih hi' (fun l hl => hs l (Finset.mem_insert_of_mem hl)) A' b' ha' hz' k
    exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr hu))

end Differences

end Frequencies
end Heat.Flows
