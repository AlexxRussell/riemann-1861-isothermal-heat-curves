module

public import Heat.Helmholtz.Invariant

@[expose] public section

/-! The five disjoint classes.  Pairwise independence means independence on
an open dense set. No pair is required to be regular on the entire domain. -/

noncomputable section
namespace Heat.Helmholtz
open Flows Real Matrix Set Filter MeasureTheory
open scoped Topology ContDiff

variable {B : Set Point} {a b c : Scalar} {p : Point} {μ₁ μ₂ μ₃ : ℝ}

def IndependentPairs (B : Set Point) (a b c : Scalar) : Prop :=
  Active B a b ∧ Active B b c ∧ Active B c a

def RankCase (B : Set Point) (a b c : Scalar) (n : ℕ) : Prop :=
  Varying B a b c ∧ IndependentPairs B a b c ∧ genericRank B a b c = n

inductive Class where
  | constant
  | dependent
  | one
  | two
  | three
  deriving DecidableEq

def Belongs (B : Set Point) (a b c : Scalar) : Class → Prop
  | .constant => Constant B a ∨ Constant B b ∨ Constant B c
  | .dependent => Varying B a b c ∧ ¬ IndependentPairs B a b c
  | .one => RankCase B a b c 1
  | .two => RankCase B a b c 2
  | .three => RankCase B a b c 3

theorem unique_class {i j : Class} (hi : Belongs B a b c i) (hj : Belongs B a b c j) : i = j := by
  cases i <;> cases j <;> first | rfl | simp only [Belongs,RankCase,Varying] at hi hj
  all_goals grind

theorem partition (h : Triple B a b c μ₁ μ₂ μ₃) (ho : IsOpen B)
    (hc : IsPreconnected B) : ∃! i, Belongs B a b c i := by
  have aux (i : Class) (hi : Belongs B a b c i) : ∃! j, Belongs B a b c j :=
    ⟨i,hi,fun _ hj => unique_class hj hi⟩
  by_cases hv : Varying B a b c
  · by_cases hi : IndependentPairs B a b c
    · have hm := (generic_bounds B a b c).1
      have hb := nonconstant_bound h ho hc hv
      have ht : genericRank B a b c = 1 ∨ genericRank B a b c = 2 ∨
          genericRank B a b c = 3 := by omega
      rcases ht with ht | ht | ht
      · exact aux .one ⟨hv,hi,ht⟩
      · exact aux .two ⟨hv,hi,ht⟩
      · exact aux .three ⟨hv,hi,ht⟩
    exact aux .dependent ⟨hv,hi⟩
  apply aux .constant
  simp only [Belongs,Varying] at *
  tauto

theorem independent_dense (h : Triple B a b c μ₁ μ₂ μ₃) (ho : IsOpen B)
    (hc : IsPreconnected B) (hi : IndependentPairs B a b c) :
    Generic B (fun x => regular a b x ∧ regular b c x ∧ regular c a x ∧
      arcRank a b B x = genericRank B a b c ∧ arcRank b c B x = genericRank B a b c ∧
      arcRank c a B x = genericRank B a b c) := by
  apply (generic_simultaneous h ho hc).imp
  rintro _ _ ⟨_,h₁,h₂,h₃⟩
  obtain ⟨hr,hm⟩ := h₁ hi.1
  obtain ⟨hr',hm'⟩ := h₂ hi.2.1
  obtain ⟨hr'',hm''⟩ := h₃ hi.2.2
  exact ⟨hr,hr',hr'',hm,hm',hm''⟩

theorem pair_one_iff : pairRank B a b = 1 ↔ ∀ x ∈ B, first a b x = 0 := by
  constructor
  · intro h
    apply zero_on
    intro hn
    unfold pairRank at h
    split_ifs at h <;> contradiction
  intro h
  have hf : ¬ HasNonzero B (first a b) := by
    rintro ⟨x,hx,hn⟩
    exact hn (h _ hx)
  have hw : ¬ HasNonzero B (wedge a b) := by
    rintro ⟨x,hx,hn⟩
    exact wedge_first hn (h _ hx)
  have hv : ¬ HasNonzero B (volume a b) := by
    rintro ⟨x,hx,hn⟩
    exact wedge_first (volume_wedge hn) (h _ hx)
  simp [pairRank,hv,hw,hf]

theorem rank_tests (h : Triple B a b c μ₁ μ₂ μ₃) (ho : IsOpen B)
    (hc : IsPreconnected B) (hn : ¬ Constant B c) (ha : Active B a b) :
    (genericRank B a b c = 1 ↔ ∀ x ∈ B, first a b x = 0) ∧
    (genericRank B a b c = 2 ↔ HasNonzero B (first a b) ∧ ∀ x ∈ B, wedge a b x = 0) ∧
    (genericRank B a b c = 3 ↔ HasNonzero B (wedge a b)) := by
  rw [← active_rank h ho hc ha]
  refine ⟨pair_one_iff,?_⟩
  have hv : ¬ HasNonzero B (volume a b) := by
    rintro ⟨x,hx,hx'⟩
    obtain ⟨k,hk,_⟩ := constant_of_volume h ho hc hx hx'
    exact hn ⟨k,hk⟩
  have hw : (∀ x ∈ B, wedge a b x = 0) ↔ ¬ HasNonzero B (wedge a b) := by
    refine ⟨?_,zero_on⟩
    rintro h' ⟨x,hx,hx'⟩
    exact hx' (h' x hx)
  rw [hw,pairRank,ite_eq_right hv]
  split_ifs <;> grind

end Heat.Helmholtz
