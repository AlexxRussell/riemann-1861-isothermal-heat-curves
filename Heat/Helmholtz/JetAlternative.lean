module

public import Heat.Helmholtz.JetChoice

@[expose] public section

/-! On any open set the compact parameter test yields a common simple branch, a persistent double branch, or an open set of ordinary points. -/

noncomputable section
namespace Heat.Helmholtz.ScalarJet
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line


open Conic Polynomial
open scoped Polynomial


variable {U : Set Point} {F G : Point → RingC} {K : Set ℂ}

def derivativeFamily (F : Point → RingC) (x : Point) := (F x).derivative

structure Family (U : Set Point) (F G : Point → RingC) : Prop where
  quad : smooth U F
  cubic : smooth U G
  first : smooth U (derivativeFamily F)
  second : smooth U (derivativeFamily (derivativeFamily F))
  short : ∀ x ∈ U, ∀ z, common (derivativeFamily F) F x z →
    (F x).derivative.derivative.eval z ≠ 0

def Clear (F G : Point → RingC) (K : Set ℂ) (x : Point) := ∀ z ∈ K, ¬ common F G x z

lemma Family.trichotomy (h : Family U F G) (hk : IsCompact K) (ho : IsOpen U) (hn : U.Nonempty) :
    (∃ W, IsOpen W ∧ W.Nonempty ∧ W ⊆ U ∧ ∀ y ∈ W, Clear F G K y) ∨
    Branch (common F G) (simpleAt F) U ∨
    Branch (common (derivativeFamily F) F) (simpleAt (derivativeFamily F)) U := by
  by_cases ha : ∀ x ∈ U, ∃ z ∈ K, common F G x z
  · right
    by_cases hb : ∀ x ∈ U, ∃ z ∈ K, common (derivativeFamily F) F x z
    · obtain ⟨x,hx⟩ := hn
      exact Or.inr (branch_choice hk ho h.first h.quad h.second hb hx
        (fun _ _ ht => h.short x hx _ ht))
    push Not at hb
    obtain ⟨x,hx,he⟩ := hb
    exact Or.inl (branch_choice hk ho h.quad h.cubic h.first ha hx
      (fun z hz ht hh => he z hz ⟨hh,ht.1⟩))
  push Not at ha
  obtain ⟨x,hx,he⟩ := ha
  have hp : ∀ᶠ y in 𝓝 x, Clear F G K y :=
    compact_avoids hk (fun z hz => absent h.quad h.cubic hx (he z hz))
  obtain ⟨V,hv,hV,hy⟩ := mem_nhds_iff.mp hp
  exact Or.inl ⟨V ∩ U,hV.inter ho,⟨x,hy,hx⟩,inter_subset_right,fun _ hw => hv hw.1⟩

end Heat.Helmholtz.ScalarJet
