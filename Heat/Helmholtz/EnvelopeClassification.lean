module

public import Heat.Helmholtz.EnvelopeBranches
public import Heat.Flows.SnapshotFour

@[expose] public section

/-! The generic rank-three alternatives for a classical heat system.
One pair of actual snapshots serves on the entire connected domain.
The envelope data are common to all members of the spatial space. -/

noncomputable section
namespace Heat.Helmholtz.Fiber
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

namespace Envelope

variable {p : Labels} {x : Point} {T F : Labels → ℝ}

open Bivariate Snapshot

variable {B : Set Point} {I : Set ℝ} {a b w f g : Scalar} {u : ℝ → Scalar} {t s : ℝ}
    {N : Labels → Point} {A : Labels → ℝ}


def SingularCase (B : Set Point) (a b f g : Scalar) : Prop :=
  IsAffine B a b f g ∨
    (¬ IsAffine B a b f g ∧ ∃ c, Uniform B f g c ∧ Generic B (ParallelAt B a b f g c)) ∨
    (¬ IsAffine B a b f g ∧ (¬ ∃ c, Uniform B f g c) ∧ Generic B (CurvedAt B a b f g))

def Classification (B : Set Point) (a b f g : Scalar) : Prop :=
  ((∃ x ∈ B, obstruction f g x ≠ 0) ∧
    ∃ w, Space B a b w ∧ ∀ c, Space B a b c ↔ FourSpace B f g w c) ∨
  ((∀ x ∈ B, obstruction f g x = 0) ∧ SingularCase B a b f g)

lemma oriented (h : System B I a b u) (ht : t ∈ I) (hs : s ∈ I)
    (hr : pairRank B (u t) (u s) = 3)
    (hz : ∀ y ∈ B, obstruction (u t) (u s) y = 0)
    (hw : ∃ x ∈ B, wedge (u t) (u s) x 0 ≠ 0) :
    Classification B a b (u t) (u s) := by
  refine .inr ⟨hz,?_⟩
  have ha : AnalyticOnNhd ℝ (fun x => wedge (u t) (u s) x 0) B := fun y hy =>
    anaCoord (anaWedge (h.analytic t ht y hy) (h.analytic s hs y hy)) 0
  have hG := generic_nonzero h.dom h.conn ha hw
  by_cases hn : IsAffine B a b (u t) (u s)
  · exact .inl hn
  by_cases hm : ∃ c, Uniform B (u t) (u s) c
  · obtain ⟨c,hc⟩ := hm
    refine .inr (.inl ⟨hn,c,hc,hG.imp ?_⟩)
    intro x hx hx'
    obtain ⟨N,A,e⟩ := access h ht hs hr hz hx hx'
    exact e.straight_branch h ht hs hx hc
  refine .inr (.inr ⟨hn,hm,?_⟩)
  have h' : Generic B (fun x => ∀ᶠ y in 𝓝 x, CurvedAt B a b (u t) (u s) y) := by
    apply refine_dense h.dom hG (fun _ he => eventually_eventually_nhds.mpr he)
    intro x hx hx'
    obtain ⟨N,A,e⟩ := access h ht hs hr hz hx hx'
    exact e.moving h ht hs hx hn hm
  exact h'.imp (fun _ _ hh => hh.self_of_nhds)

theorem classify_pair (h : System B I a b u) (ht : t ∈ I) (hs : s ∈ I)
    (hr : pairRank B (u t) (u s) = 3) :
    Classification B a b (u t) (u s) ∨ Classification B a b (u s) (u t) := by
  by_cases hz : ∃ x ∈ B, obstruction (u t) (u s) x ≠ 0
  · obtain ⟨p,hp,hp'⟩ := hz
    exact .inl (.inl ⟨⟨p,hp,hp'⟩,h.four_space ht hs hp hp'⟩)
  push Not at hz
  by_cases hw : ∃ x ∈ B, wedge (u t) (u s) x 0 ≠ 0
  · exact .inl (oriented h ht hs hr hz hw)
  obtain ⟨hw',hz',_⟩ := Singular.reverse_access (h.analytic _ ht) (h.analytic _ hs) hr hz hw
  obtain ⟨y,hy,he⟩ := (rank_three_data hr).2
  have hm := first_regular (wedge_first he)
  have hr' := (h.pair_independent hs ht ⟨y,hy,regular_swap hm⟩ ht hs ⟨y,hy,hm⟩).trans hr
  exact .inr (oriented h hs ht hr' hz' hw')

theorem classify (h : System B I a b u) (hr : IsGreatest (arcRank a b B '' B) 3) :
    ∃ t ∈ I, ∃ s ∈ I, Active B (u t) (u s) ∧ pairRank B (u t) (u s) = 3 ∧
      Classification B a b (u t) (u s) := by
  obtain ⟨x,hx,_⟩ := hr.1
  obtain ⟨t,ht,s,hs,he⟩ := spanning_pair (h.spans x hx)
  obtain ⟨m,⟨_,_,hm,_,hp⟩,_⟩ := h.generic ⟨x,hx⟩
  have hm' := hm.unique hr
  have hts := (hp t ht s hs ⟨x,hx,he⟩).trans hm'
  rcases classify_pair h ht hs hts with h'|h'
  · exact ⟨t,ht,s,hs,⟨x,hx,he⟩,hts,h'⟩
  have ha : Active B (u s) (u t) := ⟨x,hx,regular_swap he⟩
  exact ⟨s,hs,t,ht,ha,(hp s hs t ht ha).trans hm',h'⟩

end Envelope

end Heat.Helmholtz.Fiber
