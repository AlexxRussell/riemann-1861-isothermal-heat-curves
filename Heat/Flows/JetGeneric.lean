module

public import Heat.Flows.JetCover

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace JetSpace
open Thermal FiniteHeat Snapshot TopologicalSpace

variable {B : Set Point} {I : Set ℝ} {E : Point → Point → Prop} {u : ℝ → Scalar}
    {x : Point} {t : ℝ} {ho : IsOpen B} {hi : IsOpen I}

open Avoid

variable {a b : Scalar} {p v : Point} {d k : ℕ}


theorem countable_intersection (h : Chart B a b) (hi : IsOpen I)
    (ht : Thin B I a b fun _ _ => True) :
    IsGδ (Spanners h hi) ∧ Dense (Spanners h hi) := by
  obtain ⟨s,hc,hs⟩ := ht
  let := hc.to_subtype
  have he : Spanners h hi = ⋂ S : s, S.val.passes h.dom hi := by
    ext F
    rw [mem_iInter,detects_all h hi F]
    constructor
    · exact fun hf S z hz => hf _ (S.val.inside z hz) _ (S.val.genuine z hz)
    intro hf p hp v hv
    obtain ⟨S,hS,hw⟩ := hs p hp v hv trivial
    exact S.detects h hp hw (hf ⟨S,hS⟩)
  rw [he]
  exact ⟨IsGδ.iInter_of_isOpen (fun S => (S.val.dense h.dom hi).1),
    dense_iInter_of_isOpen (fun S => (S.val.dense h.dom hi).1)
      (fun S => (S.val.dense h.dom hi).2)⟩

def stratum (B : Set Point) (I : Set ℝ) (a b : Scalar) (k : ℕ) (p v : Point) :=
  FiniteDimensional ℝ (Fixed.traces B (fibres a b) I p v) ∧
    Module.finrank ℝ (Fixed.traces B (fibres a b) I p v) = k

/-- A dense G-delta of spanning solutions when the low strata are
covered by countably many patches of dimension below their signal rank. -/
theorem generic (h : Chart B a b) (hi : IsOpen I)
    (hz : ∀ p ∈ B, ∀ v, ¬Fixed.Z₀ B (fibres a b) I a b p v)
    (ht : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → Thin B I a b (stratum B I a b k)) :
    IsGδ (Spanners h hi) ∧ Dense (Spanners h hi) ∧
      ∃ u, solves B (fibres a b) I u ∧ ∀ p ∈ B, Spanning u I p := by
  obtain ⟨s,hs,hs'⟩ := high_cover h hi
  choose C hc hh using fun k : ↥(Set.Icc 1 3 : Set ℕ) =>
    ht k.val k.property.1 k.property.2
  have hl : Thin B I a b fun _ _ => True := by
    refine ⟨s ∪ ⋃ k, C k,hs.union (Set.countable_iUnion hc),fun p hp v hv _ => ?_⟩
    by_cases hm : Fixed.small B (fibres a b) I p v 3
    · obtain ⟨hf,he⟩ := hm
      let j := Module.finrank ℝ (Fixed.traces B (fibres a b) I p v)
      have hj : 1 ≤ j := by
        by_contra! hg
        exact hz p hp v ⟨hv,Submodule.finrank_eq_zero.mp (Nat.lt_one_iff.mp hg)⟩
      let k : ↥(Set.Icc 1 3 : Set ℕ) := ⟨j,hj,he⟩
      obtain ⟨S,hS,hw⟩ := hh k p hp v hv ⟨hf,rfl⟩
      exact ⟨S,Or.inr (mem_iUnion.mpr ⟨k,hS⟩),hw⟩
    obtain ⟨S,hS,hw⟩ := hs' p hp v hv hm
    exact ⟨S,Or.inl hS,hw⟩
  obtain ⟨hg,hd⟩ := countable_intersection h hi hl
  obtain ⟨F,hF⟩ := hd.nonempty
  exact ⟨hg,hd,field F,solves_field F,hF⟩

end JetSpace
end Heat.Flows
