module

public import Heat.Flows.SpectralAnnihilator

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

variable {x : RealRow} {A B : RealTable}


def Slot.head (L : Words → RealRow) : Slot → RealRow
  | word w => L w
  | fill v => fun i => if wt i = 2 then v i else 0

def heads (K : Pick) (L : Words → RealRow) := Matrix.of fun i => (K i).head L

lemma Slot.high (hl : LeadingRows r L) (s : Slot) :
    Leading (s.output r) s.weight (s.head L) := by
  cases s with
  | word w => exact hl w
  | fill v =>
    intro j
    change High (C (v j)) (wt j) 2 (if wt j = 2 then v j else 0)
    by_cases he : wt j = 2
    · rw [ite_eq_left he,he]
      exact High.const _ _
    rw [ite_eq_right he]
    have hw : wt j ≤ 2 := by fin_cases j <;> decide
    exact (High.const _ _).raise (lt_of_le_of_ne hw he)

lemma packed (hl : LeadingRows r L) :
    High (pack K r).det 4 (amount K) (heads K L).det :=
  high_det (m := fun i => (K i).weight) (fun i => Slot.high hl (K i))

lemma Best.singular (h : Best R U K) (hp : p ∈ U) (hk : 18 ≤ amount K)
    (hr : Ranked K) (hl : LeadingRows (R p) L) (hf : Frozen A B L) :
    (heads K L).det = 0 := by
  have ht := amount_fee K
  obtain ⟨y,hy,he⟩ := h.perp hp (by omega) hl hf
  apply Spectral.singular y hy
  intro i
  change (K i).head L ⬝ᵥ y = 0
  cases hw : K i with
  | word w => exact he w
  | fill v =>
    have hh : (dummy K).Nonempty := ⟨i,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,by rw [hw];rfl⟩⟩
    have := hr.amount_le.2 hh
    omega

theorem Best.degree_bound (h : Best R U K) (hp : p ∈ U) (hr : Ranked K)
    (hl : LeadingRows (R p) L) (hf : Frozen A B L) (hn : (pack K (R p)).det ≠ 0) :
    (pack K (R p)).det.natDegree ≤ 6 ∧
      ((dummy K).Nonempty → (pack K (R p)).det.natDegree ≤ 5) := by
  have hd := packed (K := K) hl
  have he := hd.bound hn
  obtain ⟨hb,hc⟩ := hr.amount_le
  constructor
  · by_cases hh : 18 ≤ amount K
    · rw [h.singular hp hh hr hl hf] at hd
      have := hd.strict hn
      omega
    omega
  intro hh
  have := hc hh
  omega

end Spectral
end Heat.Flows
