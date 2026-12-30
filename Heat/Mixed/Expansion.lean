module

public import Heat.Mixed.Coefficients

@[expose] public section

/-! Splitting a quartic according to the parity of its exponents. -/

noncomputable section
namespace Heat.Normal
open MvPolynomial

def even4 (A B C' P Q R : ℝ) :=
  C A*x^4 + C B*y^4 + C C'*z^4 + C P*(x^2*y^2) + C Q*(x^2*z^2) + C R*(y^2*z^2)

def evenPart (h : Poly) :=
  even4 (coeff3 h 4 0 0) (coeff3 h 0 4 0) (coeff3 h 0 0 4)
    (coeff3 h 2 2 0) (coeff3 h 2 0 2) (coeff3 h 0 2 2)

def oddPart (h : Poly) :=
    x*y*D (coeff3 h 3 1 0) (coeff3 h 1 3 0) (coeff3 h 1 1 2) +
    x*z*D (coeff3 h 3 0 1) (coeff3 h 1 2 1) (coeff3 h 1 0 3) +
    y*z*D (coeff3 h 2 1 1) (coeff3 h 0 3 1) (coeff3 h 0 1 3)

def degreeFour : Finset (Ix →₀ ℕ) :=
  {idx 4 0 0,idx 0 4 0,idx 0 0 4,idx 2 2 0,idx 2 0 2,idx 0 2 2,
   idx 3 1 0,idx 1 3 0,idx 1 1 2,idx 3 0 1,idx 1 2 1,idx 1 0 3,
   idx 2 1 1,idx 0 3 1,idx 0 1 3}

set_option synthInstance.maxSize 4096 in
private theorem exponents : ∀ i j k : Fin 5, i.val + j.val + k.val = 4 →
    i.val = 4 ∧ j.val = 0 ∧ k.val = 0 ∨
    i.val = 0 ∧ j.val = 4 ∧ k.val = 0 ∨
    i.val = 0 ∧ j.val = 0 ∧ k.val = 4 ∨
    i.val = 2 ∧ j.val = 2 ∧ k.val = 0 ∨
    i.val = 2 ∧ j.val = 0 ∧ k.val = 2 ∨
    i.val = 0 ∧ j.val = 2 ∧ k.val = 2 ∨
    i.val = 3 ∧ j.val = 1 ∧ k.val = 0 ∨
    i.val = 1 ∧ j.val = 3 ∧ k.val = 0 ∨
    i.val = 1 ∧ j.val = 1 ∧ k.val = 2 ∨
    i.val = 3 ∧ j.val = 0 ∧ k.val = 1 ∨
    i.val = 1 ∧ j.val = 2 ∧ k.val = 1 ∨
    i.val = 1 ∧ j.val = 0 ∧ k.val = 3 ∨
    i.val = 2 ∧ j.val = 1 ∧ k.val = 1 ∨
    i.val = 0 ∧ j.val = 3 ∧ k.val = 1 ∨
    i.val = 0 ∧ j.val = 1 ∧ k.val = 3 := by
  decide +kernel

theorem four_terms {d : Ix →₀ ℕ} (h : d.degree = 4) : d ∈ degreeFour := by
  rw [Finsupp.degree_eq_sum,Fin.sum_univ_three] at h
  rw [← idx_eta d]
  simp only [degreeFour,Finset.mem_insert,Finset.mem_singleton,idx_eq]
  exact exponents ⟨d 0,by omega⟩ ⟨d 1,by omega⟩ ⟨d 2,by omega⟩ h

set_option maxHeartbeats 800000 in
lemma expand_four (h : Poly) (hd : h.IsHomogeneous 4) :
    h = evenPart h + oddPart h := by
  have he : h = ∑ d ∈ degreeFour, monomial d (h.coeff d) := by
    refine h.as_sum.trans (Finset.sum_subset ?_ ?_)
    · intro d h'
      apply four_terms
      by_contra! hn
      exact (mem_support_iff.mp h') (hd.coeff_eq_zero hn)
    intro d _ h'
    simp [notMem_support_iff.mp h']
  refine he.trans ?_
  norm_num [degreeFour,Finset.sum_insert,monomial_idx,evenPart,even4,oddPart,D,coeff3]
  ring

end Heat.Normal
