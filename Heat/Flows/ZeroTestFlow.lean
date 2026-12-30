module

public import Heat.Flows.ZeroTestBall
public import Heat.Flows.FieldDimension
public import Mathlib.Data.Nat.Pairing

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace ZeroTest
open MeasureTheory
open scoped ENNReal ContDiff

variable {B D : Set Point} {p : Point} {r : ℝ} {T : Scalar}

open Snapshot Heat.Helmholtz
variable {q : Point} {I : Set ℝ} {u : ℝ → Scalar} {a b : Scalar} {τ : ℕ → ℝ}

def test (u : ℝ → Scalar) (τ : ℕ → ℝ) (i : ℕ) (x : Point) : ℝ :=
  let v := Heat.Helmholtz.tangent (u (τ (Nat.unpair i).1)) (u (τ (Nat.unpair i).2)) x
  v ⬝ᵥ v

lemma nonzero_iff (u : ℝ → Scalar) (τ : ℕ → ℝ) (x : Point) :
    (∃ i, test u τ i x ≠ 0) ↔ ∃ s ∈ range τ, ∃ t ∈ range τ, regular (u s) (u t) x := by
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨_,mem_range_self (Nat.unpair i).1,_,mem_range_self (Nat.unpair i).2,
      fun he => hi (dotProduct_self_eq_zero.mpr he)⟩
  rintro ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,hr⟩
  refine ⟨Nat.pair i j,?_⟩
  simp only [test,Nat.unpair_pair,ne_eq,dotProduct_self_eq_zero]
  exact hr

theorem sample_iff (h : Chart B a b) (hc : IsPreconnected B) (hi : IsOpen I)
    (hu : ClassicalOn B I u) (hb : ∀ t ∈ I, basicOnArcs a b B (u t))
    (hτ : range τ ⊆ I) (hd : I ⊆ closure (range τ)) :
    (∀ p ∈ B, Spanning u I p) ↔ ∀ p ∈ B, ∃ j, test u τ j p ≠ 0 := by
  constructor
  · intro hw
    have H : System B I a b u := ⟨h,hc,hi,hu,hb,hw⟩
    exact fun p hp => (nonzero_iff _ _ p).mpr (H.sample hp hτ hd)
  intro ht p hp
  obtain ⟨s,hs,t,ht,hr⟩ := (nonzero_iff _ _ p).mp (ht p hp)
  exact (h.spanning_iff hp (fun t ht x hx => (hu.heat t ht x hx).1) hb).mpr
    ⟨s,hτ hs,t,hτ ht,hr⟩

lemma smooth_test (ho : IsOpen B) (hi : IsOpen I) (hu : ClassicalOn B I u)
    (hτ : range τ ⊆ I) : smooth B (test u τ) := by
  intro j x hx
  have ha (i) := hu.spatial_analytic ho hi (τ i) (hτ (mem_range_self i)) x hx
  have ht := anaTangent (ha (Nat.unpair j).1) (ha (Nat.unpair j).2)
  exact (anaDot ht ht).contDiffAt


theorem samples_exist (hn : I.Nonempty) :
    ∃ τ : ℕ → ℝ, range τ ⊆ I ∧ I ⊆ closure (range τ) := by
  let : Nonempty I := hn.to_subtype
  obtain ⟨f,hf⟩ := TopologicalSpace.exists_dense_seq I
  refine ⟨Subtype.val ∘ f,?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact (f i).property
  intro t ht
  rw [Set.range_comp]
  exact image_closure_subset_closure_image continuous_subtypeVal
    (mem_image_of_mem Subtype.val (show (⟨t,ht⟩ : I) ∈ closure (range f) from hf _))

/-- An integral spanning criterion for any basic classical solution.
The same countable set of times tests the gradient rank at every point. -/
theorem integral_spanning (hr : 0 < r) (h : Chart (ball q r) a b)
    (hi : IsOpen I) (hu : ClassicalOn (ball q r) I u)
    (hb : ∀ t ∈ I, basicOnArcs a b (ball q r) (u t))
    (hτ : range τ ⊆ I) (hd : I ⊆ closure (range τ)) :
    (∀ x ∈ ball q r, Spanning u I x) ↔
    ∀ n, (∫⁻ x in balls q r n, density (total (balls q r) (test u τ)) x) < ⊤ :=
  (sample_iff h (preconnected_ball _ _) hi hu hb hτ hd).trans
    (criterion (exhaustion q hr) (smooth_test h.dom hi hu hτ))

end ZeroTest
end Heat.Flows
