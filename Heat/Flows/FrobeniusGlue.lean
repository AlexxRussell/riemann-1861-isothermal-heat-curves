module

public import Heat.Flows.FrobeniusLocal

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Frobenius
open Metric
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {F : ℝ → E → E} {a b c t : ℝ} {K : ℝ≥0} {f g : ℝ → E}


lemma Sol.congr (hf : Sol F a b f) (he : EqOn g f (Icc a b)) : Sol F a b g := by
  intro s hs
  rw [he hs]
  exact (hf s hs).congr_of_mem (fun _ h => he h) hs

lemma Sol.join (hc : c ∈ Icc a b) (hf : Sol F a c f) (hg : Sol F c b g) (he : f c = g c) :
    ∃ h, Sol F a b h ∧ EqOn h f (Icc a c) ∧ EqOn h g (Icc c b) := by
  let h := fun s => if s ≤ c then f s else g s
  have hl : EqOn h f (Icc a c) := fun _ hs => ite_eq_left hs.2
  have hr : EqOn h g (Icc c b) := by
    intro s hs
    rcases hs.1.eq_or_lt with rfl|ht
    · exact (ite_eq_left le_rfl).trans he
    exact ite_eq_right ht.not_ge
  have fl := hf.congr hl
  have gr := hg.congr hr
  refine ⟨h,?_,hl,hr⟩
  intro s hs
  rcases lt_trichotomy s c with h₁|rfl|h₂
  · apply (fl s ⟨hs.1,h₁.le⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h₁)]
      with y hy hy'
    exact ⟨hy.1,le_of_lt hy'⟩
  · rw [← Icc_union_Icc_eq_Icc hc.1 hc.2]
    exact (fl s ⟨hc.1,le_rfl⟩).union (gr s ⟨le_rfl,hc.2⟩)
  apply (gr s ⟨h₂.le,hs.2⟩).mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h₂)]
    with y hy hy'
  exact ⟨le_of_lt hy',hy.2⟩

end Frobenius
end Heat.Flows
