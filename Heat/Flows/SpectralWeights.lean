module

public import Heat.Flows.SpectralRanked
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

noncomputable section
namespace Heat.Flows
open Filter Set


namespace Spectral
open Polynomial Module

open Matrix
open scoped Topology
variable {p : Labels} {U : Set Labels} {t : ℝ}

variable {K : Pick} {R : Rows} {i : Fin 4} {k : ℕ}


def order (K : Pick) := Tuple.sort fun i => (K i).fee

lemma sorted (K : Pick) : Monotone (fun i => (K (order K i)).fee) :=
  Tuple.monotone_sort (fun i => (K i).fee)

lemma Ranked.position (h : Ranked K) {w : Words} (hw : K (order K i) = Slot.word w) :
    w.length ≤ i.val := by
  have he (j : Fin w.length) : ∃ a : Fin i.val,
      (K (order K ⟨a.val,lt_trans a.isLt i.isLt⟩)).fee = 2*j.val := by
    obtain ⟨b,hb⟩ := h.prior _ w hw j.val j.isLt
    obtain ⟨c,rfl⟩ := (order K).surjective b
    have hc : c < i := by
      by_contra! h'
      have hm : (K (order K i)).fee ≤ (K (order K c)).fee := sorted K h'
      rw [hw,Slot.fee,hb] at hm
      omega
    exact ⟨⟨c.val,hc⟩,hb⟩
  choose f hf using he
  have hin : Function.Injective f := by
    intro a b he
    have hh := hf a
    rw [he,hf] at hh
    exact Fin.ext (by omega)
  simpa using Fintype.card_le_of_injective f hin

lemma Ranked.weight (h : Ranked K) (i : Fin 4) : (K (order K i)).weight ≤ 3+i.val := by
  cases he : K (order K i) with
  | fill v => rw [Slot.weight];omega
  | word w => exact Nat.add_le_add_left (h.position he) _

lemma Ranked.last (h : Ranked K) (hd : (dummy K).Nonempty) :
    (K (order K 3)).weight = 2 := by
  obtain ⟨j,hj⟩ := hd
  have hh := dummy_ne hj
  obtain ⟨i,rfl⟩ := (order K).surjective j
  have hm : (K (order K i)).fee ≤ (K (order K 3)).fee := sorted K (by omega)
  have hc := h.cap (order K 3)
  cases he : K (order K 3) with
  | fill v => rfl
  | word w =>
    rw [he,Slot.fee] at hm hc
    omega

theorem Ranked.amount_le (h : Ranked K) :
    amount K ≤ 18 ∧ ((dummy K).Nonempty → amount K ≤ 14) := by
  unfold amount
  rw [← Equiv.sum_comp (order K) (fun j => (K j).weight),Fin.sum_univ_four]
  have h₀ : (K (order K 0)).weight ≤ 3 := h.weight 0
  have h₁ : (K (order K 1)).weight ≤ 4 := h.weight 1
  have h₂ : (K (order K 2)).weight ≤ 5 := h.weight 2
  have h₃ : (K (order K 3)).weight ≤ 6 := h.weight 3
  exact ⟨by omega,fun hd => by have := h.last hd;omega⟩

lemma amount_fee (K : Pick) : 2*amount K ≤ 24+total K := by
  have h (s : Slot) : 2*s.weight ≤ 6+s.fee := by
    cases s <;> simp only [Slot.weight,Slot.fee] <;> omega
  unfold amount total
  rw [Finset.mul_sum]
  apply (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h (K i))).trans_eq
  rw [Finset.sum_add_distrib]
  simp

end Spectral
end Heat.Flows
