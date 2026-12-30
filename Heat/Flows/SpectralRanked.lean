module

public import Heat.Flows.SpectralStabilize
public import Mathlib.Data.Fin.Tuple.Sort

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


lemma dummy_ne (hi : i ∈ dummy K) : (K i).fee = 7 := (Finset.mem_filter.mp hi).2

lemma gap_of_dummy (hd : (dummy K).Nonempty) : ∃ k, Gap K k := by
  by_contra h
  have he (k : Fin 4) : ∃ j, (K j).fee = 2*k.val := by
    by_contra! h'
    exact h ⟨_,show k.val ≤ 3 by omega,h'⟩
  choose f hf using he
  have hin : Function.Injective f := by
    intro j k h
    apply Fin.ext
    have hh := hf j
    rw [h,hf] at hh
    omega
  obtain ⟨i,hi⟩ := hd
  obtain ⟨j,rfl⟩ := Finite.surjective_of_injective hin i
  have he := dummy_ne hi
  rw [hf] at he
  omega

theorem Best.maximal (h : Best R U K) (ho : IsOpen U) (hp : p ∈ U)
    (hr : ClosedAt R p) (hn : (pack K (R p)).det ≠ 0) :
    Maximal (spanAt R p) (dummy K) (pack K (R p)) := by
  by_cases hd : (dummy K).Nonempty
  · obtain ⟨k,g⟩ := gap_of_dummy hd
    apply maximal_of_span hn
    intro t ht
    refine ⟨rowsBelow K k,?_,h.stable_span ho hp hr g ht⟩
    intro i hi hi'
    have he := dummy_ne hi'
    have hk := g.1
    change (K i).fee < 2*k at hi
    omega
  exact fun _ _ i hi => (hd ⟨i,hi⟩).elim

structure Ranked (K : Pick) : Prop where
  cap : ∀ i, (K i).fee ≤ 7
  prior : ∀ i w, K i = Slot.word w → ∀ j < w.length, ∃ k, (K k).fee = 2*j

lemma Best.ranked (h : Best R U K) (ho : IsOpen U) (hp : p ∈ U) (hr : ClosedAt R p)
    (hn : (table t (pack K (R p))).det ≠ 0) : Ranked K := by
  refine ⟨h.cap hp hn,?_⟩
  intro i w hw j hj
  have hh := h.cap hp hn i
  rw [hw,Slot.fee] at hh
  by_contra! he
  exact (h.no_jump ho hp hr hn ⟨show j ≤ 3 by omega,he⟩ hw).not_ge hj.le

end Spectral
end Heat.Flows
