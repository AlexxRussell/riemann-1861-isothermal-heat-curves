module

public import Heat.Flows.FrobeniusGlue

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


variable [CompleteSpace E]

theorem Control.long (h : Control F a b K) (hc : c ∈ Icc a b)
    (n : ℕ) (hs : 2 * (K:ℝ) * (b-a) ≤ n+1) (z : E) :
    ∃ f, f c = z ∧ Sol F a b f := by
  induction n generalizing a b c z with
  | zero =>
    exact h.short hc (by simpa using hs) z
  | succ n ih =>
    let m := (a+b)/2
    have hm : m ∈ Icc a b := by
      constructor <;> unfold m <;> linarith [hc.1,hc.2]
    have hl := h.mono (u := a) (v := m) (Icc_subset_Icc le_rfl hm.2)
    have hr := h.mono (u := m) (v := b) (Icc_subset_Icc hm.1 le_rfl)
    push_cast at hs
    have h₁ : 2*(K:ℝ)*(m-a) ≤ n+1 := by unfold m; nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have h₂ : 2*(K:ℝ)*(b-m) ≤ n+1 := by unfold m; nlinarith [Nat.cast_nonneg (α := ℝ) n]
    rcases le_total c m with ht|ht
    · obtain ⟨f,hf,hf'⟩ := ih hl (show c ∈ Icc a m from ⟨hc.1,ht⟩) h₁ z
      obtain ⟨g,hg,hg'⟩ := ih hr (show m ∈ Icc m b from ⟨le_rfl,hm.2⟩) h₂ (f m)
      obtain ⟨w,hw,he,_⟩ := Sol.join hm hf' hg' hg.symm
      exact ⟨w,(he ⟨hc.1,ht⟩).trans hf,hw⟩
    obtain ⟨g,hg,hg'⟩ := ih hr (show c ∈ Icc m b from ⟨ht,hc.2⟩) h₂ z
    obtain ⟨f,hf,hf'⟩ := ih hl (show m ∈ Icc a m from ⟨hm.1,le_rfl⟩) h₁ (g m)
    obtain ⟨w,hw,_,he⟩ := Sol.join hm hf' hg' hf
    exact ⟨w,(he ⟨ht,hc.2⟩).trans hg,hw⟩

theorem Control.integrate (h : Control F a b K) (hc : c ∈ Icc a b) (z : E) :
    ∃ f, f c = z ∧ ContinuousOn f (Icc a b) ∧
      ∀ s ∈ Ioo a b, HasDerivAt f (F s (f s)) s := by
  obtain ⟨n,hn⟩ := exists_nat_gt (2*(K:ℝ)*(b-a))
  obtain ⟨f,hf,hg⟩ := h.long hc n (by linarith) z
  exact ⟨f,hf,fun _ ht => (hg _ ht).continuousWithinAt,fun _ ht =>
    (hg _ (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩

end Frobenius
end Heat.Flows
