module

public import Heat.Flows.SpectralParity
public import Mathlib.Tactic.FinCases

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


def front (i : Fin 4) : Pick :=
  ![Slot.fill (axis i), Slot.word [], Slot.word [false], Slot.word [true]]

def projected (i : Fin 4) (x y z : RealRow) : RealTable := Matrix.of ![axis i,x,y,z]

lemma fee_front (i : Fin 4) : total (front i) = 11 := by rw [total,Fin.sum_univ_four];rfl

theorem Best.project (h : Best R U K) (hp : p ∈ U)
    (hl : LeadingRows (R p) L) (hk : 12 ≤ total K) (i : Fin 4) :
    (projected i (L []) (L [false]) (L [true])).det = 0 := by
  have hz : (pack (front i) (R p)).det = 0 := by
    apply Polynomial.funext
    intro t
    rw [eval_zero,← table_det]
    by_contra hn
    have he := h p hp t _ hn
    rw [fee_front] at he
    omega
  have ht : High (pack (front i) (R p)).det 4 (∑ j, ![wt i,3,4,4] j)
      (projected i (L []) (L [false]) (L [true])).det := by
    apply high_det
    intro j
    fin_cases j
    · exact axis_lead (r := R p) i
    · exact hl []
    · exact hl [false]
    · exact hl [true]
  rw [hz] at ht
  exact ht.eq.symm.trans (by simp [pad])

lemma minor_zero (i : Fin 4) (x y z : RealRow)
    (h : (projected i x y z).det = 0) :
    ((projected i x y z).submatrix Fin.succ i.succAbove).det = 0 := by
  rw [det_succ_row_zero,Finset.sum_eq_single i] at h
  · have he : projected i x y z 0 i = 1 := Pi.single_eq_same i _
    rw [he,mul_one] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (by norm_num))
  · intro j _ hj
    rw [show projected i x y z 0 j = 0 from Pi.single_eq_of_ne hj _,mul_zero,zero_mul]
  simp

end Spectral
end Heat.Flows
