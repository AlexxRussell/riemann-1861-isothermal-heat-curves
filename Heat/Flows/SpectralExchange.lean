module

public import Heat.Flows.SpectralPick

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


lemma cheaper (u : Slot) (h : u.fee < (K i).fee) :
    total (Function.update K i u) < total K := by
  unfold total
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun j => (K j).fee) (Finset.mem_univ i),
    Function.update_self]
  refine Nat.add_lt_add_of_lt_of_le h ?_
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

lemma table_pack (t : ℝ) (R : Rows) (p : Labels) (K : Pick) (i : Fin 4) :
    table t (pack K (R p)) i = read t ((K i).output (R p)) := rfl

lemma Best.replace (h : Best R U K) (hp : p ∈ U) (t : ℝ) (u : Slot)
    (hu : u.fee < (K i).fee) :
    ((table t (pack K (R p))).updateRow i (read t (u.output (R p)))).det = 0 := by
  let L := Function.update K i u
  have he : (table t (pack K (R p))).updateRow i (read t (u.output (R p))) =
      table t (pack L (R p)) := by
    apply Matrix.ext
    intro j k
    by_cases hh : j = i
    · subst j
      rw [updateRow_self,table_pack]
      simp only [L,Function.update_self]
    rw [updateRow_ne hh,table_pack,table_pack]
    simp only [L,Function.update_of_ne hh]
  rw [he]
  exact Classical.byContradiction fun hn => (cheaper u hu).not_ge (h _ hp t L hn)

lemma Best.cap (h : Best R U K) (hp : p ∈ U) (hn : (table t (pack K (R p))).det ≠ 0)
    (i : Fin 4) : (K i).fee ≤ 7 := by
  by_contra! h'
  let v := table t (pack K (R p)) i
  have hz := h.replace hp t (Slot.fill v) h'
  have he : read t ((Slot.fill v).output (R p)) = v := funext fun _ => eval_C
  rw [he] at hz
  unfold v at hz
  rw [updateRow_eq_self] at hz
  exact hn hz

lemma in_span (K : Pick) (R : Rows) (p : Labels) :
    ∀ j ∉ dummy K, pack K (R p) j ∈ spanAt R p := by
  intro i hi
  have hh : (K i).fee ≠ 7 := by simpa [dummy] using hi
  change (K i).output (R p) ∈ _
  cases he : K i with
  | word w => exact Submodule.subset_span ⟨w,rfl⟩
  | fill v => exact (hh (he ▸ rfl)).elim

end Spectral
end Heat.Flows
