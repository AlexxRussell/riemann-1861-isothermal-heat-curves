module

public import Heat.Helmholtz.Transitions

@[expose] public section

/-! Open dense rank strata for analytic data.  The generic value computes the
rank of the actual connected arc at every point of this set. -/

noncomputable section
namespace Heat.Helmholtz
open Flows Matrix Set Filter MeasureTheory
open scoped Topology ContDiff

open Classical

variable {B : Set Point} {P Q : Point → Prop}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Point → E}
  {a b c : Scalar} {p : Point} {μ₁ μ₂ μ₃ : ℝ}

def Generic (B : Set Point) (P : Point → Prop) : Prop :=
  ∃ U : Set Point, IsOpen U ∧ U ⊆ B ∧ B ⊆ closure U ∧ ∀ x ∈ U, P x

theorem Generic.and (h : Generic B P) (k : Generic B Q) :
    Generic B (fun x => P x ∧ Q x) := by
  obtain ⟨U,hu,hub,hd,hp⟩ := h
  obtain ⟨V,hv,hvb,he,hq⟩ := k
  refine ⟨U ∩ V,hu.inter hv,fun _ hx => hub hx.1,?_,fun x hx => ⟨hp x hx.1,hq x hx.2⟩⟩
  intro x hx
  apply mem_closure_iff.mpr
  intro W hw hx'
  obtain ⟨y,hy,hy'⟩ := mem_closure_iff.mp (hd hx) W hw hx'
  obtain ⟨z,⟨hz,hz'⟩,hz''⟩ := mem_closure_iff.mp (he (hub hy')) (W ∩ U)
    (hw.inter hu) ⟨hy,hy'⟩
  exact ⟨z,hz,hz',hz''⟩

theorem Generic.imp (h : Generic B P) (he : ∀ x ∈ B, P x → Q x) : Generic B Q := by
  obtain ⟨U,hu,hub,hd,hp⟩ := h
  exact ⟨U,hu,hub,hd,fun x hx => he x (hub hx) (hp x hx)⟩

theorem Generic.witness (h : Generic B P) (hn : B.Nonempty) : ∃ x ∈ B, P x := by
  obtain ⟨U,_,hub,hd,hp⟩ := h
  obtain ⟨x,hx⟩ := hn
  obtain ⟨y,_,hy⟩ := mem_closure_iff.mp (hd hx) univ isOpen_univ (mem_univ x)
  exact ⟨y,hub hy,hp y hy⟩

def HasNonzero (B : Set Point) (f : Point → E) : Prop := ∃ x ∈ B, f x ≠ 0

def Active (B : Set Point) (a b : Scalar) : Prop := ∃ x ∈ B, regular a b x

theorem generic_nonzero (ho : IsOpen B) (hc : IsPreconnected B)
    (hf : AnalyticOnNhd ℝ f B) (hn : HasNonzero B f) : Generic B (fun x => f x ≠ 0) := by
  let U := {x | x ∈ B ∧ f x ≠ 0}
  have hu : IsOpen U := isOpen_iff_mem_nhds.mpr fun x hx =>
    (ho.eventually_mem hx.1).and ((hf x hx.1).continuousAt.eventually_ne hx.2)
  refine ⟨U,hu,fun _ hx => hx.1,?_,fun _ hx => hx.2⟩
  intro x hx
  rw [mem_closure_iff_frequently]
  intro h
  obtain ⟨y,hy,hne⟩ := hn
  apply hne
  apply hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc hx _ hy
  filter_upwards [ho.mem_nhds hx,h] with z hz hz'
  exact not_not.mp (fun he => hz' ⟨hz,he⟩)

omit [NormedSpace ℝ E] in
lemma zero_on (hn : ¬ HasNonzero B f) : ∀ x ∈ B, f x = 0 :=
  fun x hx => not_not.mp fun h => hn ⟨x,hx,h⟩

def pairRank (B : Set Point) (a b : Scalar) : ℕ :=
  if HasNonzero B (volume a b) then 4
  else if HasNonzero B (wedge a b) then 3
  else if HasNonzero B (first a b) then 2 else 1

lemma pair_bounds (B : Set Point) (a b : Scalar) : 1 ≤ pairRank B a b ∧ pairRank B a b ≤ 4 := by
  unfold pairRank
  split_ifs <;> decide

lemma pair_inactive (h : ¬ Active B a b) : pairRank B a b = 1 := by
  have hf (x) (hx : x ∈ B) (hn : first a b x ≠ 0) : False := h ⟨x,hx,first_regular hn⟩
  have hw (x) (hx : x ∈ B) (hn : wedge a b x ≠ 0) : False := hf x hx (wedge_first hn)
  have hv (x) (hx : x ∈ B) (hn : volume a b x ≠ 0) : False := hw x hx (volume_wedge hn)
  have hv' : ¬ HasNonzero B (volume a b) := by rintro ⟨x,hx,hn⟩; exact hv x hx hn
  have hw' : ¬ HasNonzero B (wedge a b) := by rintro ⟨x,hx,hn⟩; exact hw x hx hn
  have hf' : ¬ HasNonzero B (first a b) := by rintro ⟨x,hx,hn⟩; exact hf x hx hn
  simp [pairRank,hv',hw',hf']

theorem RegularArc.pair_bound (H : RegularArc a b B p) :
    arcRank a b B p ≤ pairRank B a b := by
  unfold pairRank
  split_ifs with hv hw hf
  · exact rankOn_le_four _ _ _
  · exact H.rank_le_three (fun x hx => zero_on hv x (on_arc hx).1)
  · exact H.rank_le_two (fun x hx => zero_on hw x (on_arc hx).1)
  · exact le_of_eq (H.rank_one (fun x hx => zero_on hf x (on_arc hx).1))

theorem generic_pair (h : Triple B a b c μ₁ μ₂ μ₃) (ho : IsOpen B)
    (hc : IsPreconnected B) (hr : Active B a b) :
    Generic B (fun x => regular a b x ∧ arcRank a b B x = pairRank B a b) := by
  have ha := Reg.eigen_analytic ho h.first
  have hb := Reg.eigen_analytic ho h.second
  have he (p) (hp : p ∈ B) (hp' : regular a b p) : arcRank a b B p ≤ pairRank B a b :=
    (regular_arc h ho hp hp').pair_bound
  by_cases hv : HasNonzero B (volume a b)
  · apply (generic_nonzero ho hc (f := volume a b)
      (fun x hx => anaVolume (ha x hx) (hb x hx)) hv).imp
    intro x hx hn
    exact ⟨first_regular (wedge_first (volume_wedge hn)),
      (four_of_volume ho ha hb (mem_arc a b hx) hn).trans (by simp [pairRank,hv])⟩
  by_cases hw : HasNonzero B (wedge a b)
  · apply (generic_nonzero ho hc (f := wedge a b)
      (fun x hx => anaWedge (ha x hx) (hb x hx)) hw).imp
    intro x hx hn
    have hr' := first_regular (wedge_first hn)
    exact ⟨hr', le_antisymm (he x hx hr') (by
      simpa [pairRank,hv,hw] using three_of_wedge ho ha hb (mem_arc a b hx) hn)⟩
  by_cases hf : HasNonzero B (first a b)
  · apply (generic_nonzero ho hc (f := first a b)
      (fun x hx => anaFirst (ha x hx) (hb x hx)) hf).imp
    intro x hx hn
    have hr' := first_regular hn
    exact ⟨hr', le_antisymm (he x hx hr') (by
      simpa [pairRank,hv,hw,hf] using two_of_first ho ha hb (mem_arc a b hx) hn)⟩
  apply (generic_nonzero ho hc (f := tangent a b)
    (fun x hx => anaTangent (ha x hx) (hb x hx)) hr).imp
  intro x hx hn
  exact ⟨hn, (le_antisymm (he x hx hn) (by
    simp [pairRank,hv,hw,hf,arcRank,rankOn]))⟩

end Heat.Helmholtz
