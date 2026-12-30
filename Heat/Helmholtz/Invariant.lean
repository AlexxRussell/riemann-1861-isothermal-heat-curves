module

public import Heat.Helmholtz.Bound

@[expose] public section

/-! An intrinsic rank for triples.  Any active pair computes it and every
active pair does so simultaneously on a common open dense subset. -/

noncomputable section
namespace Heat.Helmholtz
open Flows Real Matrix Set Filter MeasureTheory
open scoped Topology ContDiff

variable {B : Set Point} {a b c : Scalar} {p : Point} {μ₁ μ₂ μ₃ : ℝ}

def genericRank (B : Set Point) (a b c : Scalar) : ℕ :=
  max (pairRank B a b) (max (pairRank B b c) (pairRank B c a))

theorem generic_bounds (B : Set Point) (a b c : Scalar) :
    1 ≤ genericRank B a b c ∧ genericRank B a b c ≤ 4 := by
  have := pair_bounds B a b
  have := pair_bounds B b c
  have := pair_bounds B c a
  unfold genericRank
  omega

theorem nonconstant_bound (h : Triple B a b c μ₁ μ₂ μ₃) (ho : IsOpen B)
    (hc : IsPreconnected B) (hn : Varying B a b c) : genericRank B a b c ≤ 3 :=
  max_le (bound_by_three h ho hc hn.2.2)
    (max_le (bound_by_three (rotateTriple h) ho hc hn.1)
      (bound_by_three (rotateTriple (rotateTriple h)) ho hc hn.2.1))

lemma rank_rotate (B : Set Point) (a b c : Scalar) :
    genericRank B a b c = genericRank B b c a := by unfold genericRank; omega

lemma pair_swap (h : Triple B a b c μ₁ μ₂ μ₃) (ho : IsOpen B)
    (hc : IsPreconnected B) : pairRank B a b = pairRank B b a := by
  by_cases ha : Active B a b
  · obtain ⟨x,hx,hx'⟩ := ha
    obtain ⟨y,_,⟨_,hy⟩,_,hy'⟩ := ((generic_pair h ho hc ⟨x,hx,hx'⟩).and
      (generic_pair (swapTriple h) ho hc ⟨x,hx,regular_swap hx'⟩)).witness ⟨x,hx⟩
    exact hy.symm.trans ((rank_swap _ _ _ _).trans hy')
  have hb : ¬ Active B b a := by
    rintro ⟨x,hx,hx'⟩
    exact ha ⟨x,hx,regular_swap hx'⟩
  rw [pair_inactive ha,pair_inactive hb]

theorem rank_permutations (h : Triple B a b c μ₁ μ₂ μ₃) (ho : IsOpen B)
    (hc : IsPreconnected B) :
    genericRank B a b c = genericRank B a c b ∧
    genericRank B a b c = genericRank B b a c ∧
    genericRank B a b c = genericRank B b c a ∧
    genericRank B a b c = genericRank B c a b ∧
    genericRank B a b c = genericRank B c b a := by
  have := pair_swap h ho hc
  have := pair_swap (rotateTriple h) ho hc
  have := pair_swap (rotateTriple (rotateTriple h)) ho hc
  unfold genericRank
  omega

lemma active_rank_eq (h : Triple B a b c μ₁ μ₂ μ₃) (ho : IsOpen B)
    (hc : IsPreconnected B) (ha : Active B a b) (hb : Active B b c) :
    pairRank B a b = pairRank B b c := by
  have hn : B.Nonempty := by obtain ⟨x,hx,_⟩ := ha; exact ⟨x,hx⟩
  obtain ⟨x,hx,⟨hab,ha'⟩,hbc,hb'⟩ := ((generic_pair h ho hc ha).and
    (generic_pair (rotateTriple h) ho hc hb)).witness hn
  exact ha'.symm.trans ((same_rank h ho hx hab hbc).trans hb')

theorem active_rank (h : Triple B a b c μ₁ μ₂ μ₃) (ho : IsOpen B)
    (hc : IsPreconnected B) (ha : Active B a b) :
    pairRank B a b = genericRank B a b c := by
  have h₁ : pairRank B b c ≤ pairRank B a b := by
    by_cases hb : Active B b c
    · exact (active_rank_eq h ho hc ha hb).symm.le
    rw [pair_inactive hb]
    exact (pair_bounds _ _ _).1
  have h₂ : pairRank B c a ≤ pairRank B a b := by
    by_cases hb : Active B c a
    · exact (active_rank_eq (rotateTriple (rotateTriple h)) ho hc hb ha).le
    rw [pair_inactive hb]
    exact (pair_bounds _ _ _).1
  exact (max_eq_left (max_le h₁ h₂)).symm

def Computes (B : Set Point) (a b : Scalar) (n : ℕ) (x : Point) : Prop :=
  Active B a b → regular a b x ∧ arcRank a b B x = n

theorem generic_computes (h : Triple B a b c μ₁ μ₂ μ₃) (ho : IsOpen B)
    (hc : IsPreconnected B) : Generic B (Computes B a b (genericRank B a b c)) := by
  by_cases ha : Active B a b
  · rw [← active_rank h ho hc ha]
    exact (generic_pair h ho hc ha).imp (fun _ _ hx _ => hx)
  exact ⟨B,ho,Subset.rfl,subset_closure,fun _ _ h' => (ha h').elim⟩

theorem generic_simultaneous (h : Triple B a b c μ₁ μ₂ μ₃) (ho : IsOpen B)
    (hc : IsPreconnected B) :
    Generic B (fun x =>
      (regular a b x ∨ regular b c x ∨ regular c a x) ∧
      Computes B a b (genericRank B a b c) x ∧ Computes B b c (genericRank B a b c) x ∧
      Computes B c a (genericRank B a b c) x) := by
  have hh := (generic_computes h ho hc).and ((generic_computes (rotateTriple h) ho hc).and
    (generic_computes (rotateTriple (rotateTriple h)) ho hc))
  rw [← rank_rotate B b c a,← rank_rotate B a b c] at hh
  exact hh.imp (fun x hx he => ⟨one_regular (h.rank x hx),he⟩)

theorem rank_bound (h : Triple B a b c μ₁ μ₂ μ₃) (ho : IsOpen B)
    (hp : p ∈ B) (hr : regular a b p) : arcRank a b B p ≤ genericRank B a b c :=
  (regular_arc h ho hp hr).pair_bound.trans (le_max_left _ _)

end Heat.Helmholtz
