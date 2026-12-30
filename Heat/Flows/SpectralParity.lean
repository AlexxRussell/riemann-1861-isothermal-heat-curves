module

public import Heat.Flows.SpectralTopDet

@[expose] public section

noncomputable section
namespace Heat.Flows
open Filter Set


namespace Spectral
open Polynomial Module

open Matrix
variable {f g : P} {a b : ℝ} {m n j : ℕ}

variable {v u : Vec} {y z : RealRow} {R : Rows} {p : Labels} {U : Set Labels}
    {K : Pick} {r : Words → Vec} {L : Words → RealRow}


lemma High.eq_degree (h : High f j n a) (ha : a ≠ 0) :
    2*f.natDegree+j = n := by
  have hh := h.eq
  have hn : f ≠ 0 := by
    rintro rfl
    simp [pad] at hh
    exact ha hh.symm
  apply (h.bound hn).eq_or_lt.resolve_right
  intro hl
  rw [← pad_degree j hn] at hl
  exact ha (hh.symm.trans (coeff_eq_zero_of_natDegree_lt hl))

lemma Leading.odd (h : Leading v 3 y) : y 0 = 0 ∧ y 3 = 0 := by
  constructor
  · by_contra hn
    have he := (h 0).eq_degree hn
    rw [show wt 0 = 0 from rfl] at he
    omega
  by_contra hn
  have he := (h 3).eq_degree hn
  rw [show wt 3 = 2 from rfl] at he
  omega

lemma Leading.even (h : Leading v 4 y) : y 1 = 0 ∧ y 2 = 0 := by
  constructor
  · by_contra hn
    have he := (h 1).eq_degree hn
    rw [show wt 1 = 1 from rfl] at he
    omega
  by_contra hn
  have he := (h 2).eq_degree hn
  rw [show wt 2 = 1 from rfl] at he
  omega

lemma High.const (a : ℝ) (j : ℕ) : High (C a) j j a := by
  unfold High pad
  rw [C_comp]
  exact ⟨natDegree_C_mul_X_pow_le _ _,by simp⟩

def axis (i : Fin 4) : RealRow := Pi.single i 1

lemma axis_lead (i : Fin 4) : Leading ((Slot.fill (axis i)).output r) (wt i) (axis i) := by
  intro j
  by_cases he : j = i
  · subst j
    exact High.const _ _
  change High (C (axis i j)) _ _ _
  rw [show axis i j = 0 from Pi.single_eq_of_ne he _,map_zero]
  exact High.zero _ _

def LeadingRows (r : Words → Vec) (L : Words → RealRow) :=
  ∀ w, Leading (r w) (3+w.length) (L w)

end Spectral
end Heat.Flows
