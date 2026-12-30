module

public import Heat.Flows.SpectralTop

@[expose] public section

noncomputable section
namespace Heat.Flows
open Filter Set


namespace Spectral
open Polynomial Module

open Matrix
variable {f g : P} {a b : ℝ} {m n j : ℕ}


def pad (j : ℕ) (f : P) := f.comp (X^2) * X^j

def High (f : P) (j n : ℕ) (a : ℝ) := Top (pad j f) n a

lemma pad_nonzero (j : ℕ) (hf : f ≠ 0) : pad j f ≠ 0 := by
  refine mul_ne_zero ?_ (pow_ne_zero _ X_ne_zero)
  intro h
  have he := ((comp_eq_zero_iff.mp h).resolve_left hf).2
  have hh := congrArg natDegree he
  simp at hh

lemma pad_degree (j : ℕ) (hf : f ≠ 0) : (pad j f).natDegree = 2*f.natDegree+j := by
  have hn := left_ne_zero_of_mul (pad_nonzero j hf)
  rw [pad,natDegree_mul_X_pow j hn,natDegree_comp,natDegree_X_pow,mul_comm]

namespace High
variable {k : ℕ}

lemma zero (j n : ℕ) : High 0 j n 0 := by simpa [High,pad] using Top.zero n

lemma bound (h : High f j n a) (hf : f ≠ 0) : 2*f.natDegree+j ≤ n := by
  rw [← pad_degree _ hf]
  exact h.le

lemma strict (h : High f j n 0) (hf : f ≠ 0) : 2*f.natDegree+j < n := by
  apply lt_of_le_of_ne (h.bound hf)
  intro he
  have hh := h.eq
  rw [← he,← pad_degree j hf,coeff_natDegree] at hh
  exact (leadingCoeff_ne_zero.mpr (pad_nonzero j hf)) hh

lemma raise (h : High f j n a) (hm : n < m) : High f j m 0 := Top.raise h hm

lemma add (h : High f j n a) (k : High g j n b) : High (f+g) j n (a+b) := by
  unfold High pad
  rw [add_comp,add_mul]
  exact Top.add h k

lemma neg (h : High f j n a) : High (-f) j n (-a) := by
  unfold High pad
  rw [neg_comp,neg_mul]
  exact Top.neg h

lemma mul (h : High f k n a) (l : High g j (m+k) b) :
    High (f*g) j (n+m) (a*b) := by
  have he := Top.mul h l
  rw [← add_assoc] at he
  apply Top.trim (j := k)
  rw [show pad j (f*g) * X^k = pad k f * pad j g by unfold pad;rw [mul_comp];ring]
  exact he

lemma sum {ι : Type*} (s : Finset ι) {f : ι → P} {a : ι → ℝ}
    (h : ∀ i, High (f i) j n (a i)) : High (∑ i ∈ s, f i) j n (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero j n
  | @insert i s hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi];exact (h i).add ih

end High

end Spectral
end Heat.Flows
