module

public import Heat.Flows.SnapshotSide

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Snapshot
open Heat.Helmholtz

variable {B U : Set Point} {I : Set ℝ} {a b f g c : Scalar} {p x : Point} {u : ℝ → Scalar}

/-- The four cases of the tangential determinant. The definition keeps
the relative density assertions and the nonempty transition set in IIIb. -/
inductive Regime
  | I | II | IIIa | IIIb
  deriving DecidableEq

def Regime.holds (a b : Scalar) (B : Set Point) : Regime → Prop
  | .I => ¬ (side a b B 1).Nonempty ∧ ¬ (side a b B (-1)).Nonempty ∧ wall a b B = B
  | .II => (side a b B 1).Nonempty ∧ ¬ (side a b B (-1)).Nonempty ∧
      B ⊆ closure (side a b B 1)
  | .IIIa => ¬ (side a b B 1).Nonempty ∧ (side a b B (-1)).Nonempty ∧
      B ⊆ closure (side a b B (-1))
  | .IIIb => (side a b B 1).Nonempty ∧ (side a b B (-1)).Nonempty ∧
      B ⊆ closure (side a b B 1 ∪ side a b B (-1)) ∧ (wall a b B).Nonempty

lemma Regime.unique {r s : Regime} (hr : r.holds a b B) (hs : s.holds a b B) : r = s := by
  cases r <;> cases s <;> first | rfl | (simp only [Regime.holds] at hr hs; tauto)

/-- No analyticity hypothesis on the original labels is needed.
For Question 9.2 this applies with arc rank two everywhere. -/
theorem System.regimes (h : System B I a b u) : ∃! r : Regime, r.holds a b B := by
  have hh : ∃ r : Regime, r.holds a b B := by
    by_cases hp : (side a b B 1).Nonempty
    · by_cases hm : (side a b B (-1)).Nonempty
      · exact ⟨.IIIb,hp,hm,h.dense_sides (hp.mono subset_union_left),h.sign_boundary hp hm⟩
      refine ⟨.II,hp,hm,?_⟩
      simpa [not_nonempty_iff_eq_empty.mp hm] using h.dense_sides (hp.mono subset_union_left)
    by_cases hm : (side a b B (-1)).Nonempty
    · refine ⟨.IIIa,hp,hm,?_⟩
      simpa [not_nonempty_iff_eq_empty.mp hp] using h.dense_sides (hm.mono subset_union_right)
    exact ⟨.I,hp,hm,by simp [wall_eq,not_nonempty_iff_eq_empty.mp hp,not_nonempty_iff_eq_empty.mp hm]⟩
  obtain ⟨r,hr⟩ := hh
  exact ⟨r,hr,fun _ hs => Regime.unique hs hr⟩


open Module

variable {ε : ℝ} {y z : Point}

/-- At arc rank two all nonzero secants and tangential derivatives
determine the same line in the space of symmetric matrices. -/
theorem first_parallel (h : RegularArc a b B p) (hr : arcRank a b B p = 2)
    (hy : y ∈ arc a b B p) (hz : z ∈ arc a b B p) (hne : gram a b z ≠ gram a b p) :
    ∃ r : ℝ, r • (gram a b z - gram a b p) = first a b y := by
  have hp := mem_arc a b h.base
  have hd := mem_directions (a := a) (b := b) hp (d := first a b y)
    (fun v hv => (normal_jets h.openDomain h.left h.right hv hy).1)
  have hf : finrank ℝ (vectorSpan ℝ (gram a b '' arc a b B p)) = 1 := by
    change 1 + finrank ℝ (vectorSpan ℝ (gram a b '' arc a b B p)) = 2 at hr
    omega
  rw [eq_span_singleton_of_mem_of_finrank_eq_one hf (gram_sub_mem a b hz hp)
    (sub_ne_zero.mpr hne), Submodule.mem_span_singleton] at hd
  exact hd

lemma sign_iff (h : RegularArc a b B p) (hr : arcRank a b B p = 2)
    (hy : y ∈ arc a b B p) (hz : z ∈ arc a b B p)
    (hn : first a b y ≠ 0) (hne : gram a b z ≠ gram a b p) :
    0 < ε * jetDisc a b y ↔ 0 < ε * disc (gram a b z - gram a b p) := by
  obtain ⟨r,he⟩ := first_parallel h hr hy hz hne
  have hr' : r ≠ 0 := fun h₀ => hn (by rw [← he,h₀,zero_smul])
  rw [jetDisc,← he,disc_smul,mul_left_comm]
  exact mul_pos_iff_of_pos_left (sq_pos_of_ne_zero hr')

lemma regular_region (h : RegularArc a b B p) (hr : arcRank a b B p = 2) :
    p ∈ region a b B ε ↔ ∃ y ∈ arc a b B p, y ∈ side a b B ε := by
  constructor
  · rintro ⟨_,z,hz,hs⟩
    have hn : ∃ y ∈ arc a b B p, first a b y ≠ 0 := by
      by_contra! he
      have := h.rank_one he
      omega
    obtain ⟨y,hy,h₀⟩ := hn
    have hne : gram a b z ≠ gram a b p := by
      intro he
      simp [he,disc] at hs
    exact ⟨y,hy,(on_arc hy).1,(sign_iff h hr hy hz h₀ hne).mpr hs⟩
  rintro ⟨y,hy,_,hs⟩
  obtain ⟨z,hz,hne⟩ := ((rank_two_test (mem_arc a b h.base)).mp hr).1
  have hn : first a b y ≠ 0 := by
    intro he
    simp [jetDisc,he,disc] at hs
  exact ⟨h.base,z,hz,(sign_iff h hr hy hz hn hne).mp hs⟩


/-- The directional test is the saturation of the pointwise test by
connected components. In particular, a point with zero jet does not
force the corresponding secant to be singular. -/
theorem System.region_iff (h : System B I a b u) (hp : p ∈ B) (hr : arcRank a b B p = 2) :
    p ∈ region a b B ε ↔ ∃ y ∈ arc a b B p, y ∈ side a b B ε := by
  obtain ⟨t,ht,s,hs,hreg⟩ := spanning_pair (h.spans p hp)
  obtain ⟨ha,he,hR⟩ := h.change ht hs hp hreg
  rw [h.toChart.region_change (h.smooth ht) (h.smooth hs) (h.basic _ ht) (h.basic _ hs)
    hp hreg,regular_region hR (he.symm.trans hr),ha]
  apply exists_congr
  intro y
  apply and_congr_right
  intro hy
  have hy' := (on_arc hy).1
  rw [h.side_change ht hs hy' (hR.reg y hy)]
  exact and_iff_right hy'

theorem region_disjoint (hr : ∀ x ∈ B, arcRank a b B x ≤ 2) :
    Disjoint (region a b B 1) (region a b B (-1)) := by
  apply disjoint_left.mpr
  rintro p ⟨hp,y,hy,hs⟩ ⟨_,z,hz,ht⟩
  have hn : gram a b y ≠ gram a b p := by
    intro he
    simp [he,disc] at hs
  have hh : arcRank a b B p = 2 :=
    le_antisymm (hr _ hp) (two_le_rankOn (mem_arc a b hp) hy hn)
  obtain ⟨r,he⟩ := parallel (((rank_two_test (mem_arc a b hp)).mp hh).2 y hy z hz)
    (sub_ne_zero.mpr hn)
  rw [he,disc_smul] at ht
  rw [one_mul] at hs
  linarith [mul_nonneg (sq_nonneg r) hs.le]

lemma System.region_nonempty (h : System B I a b u)
    (hr : ∀ x ∈ B, arcRank a b B x = 2) :
    (region a b B ε).Nonempty ↔ (side a b B ε).Nonempty := by
  constructor
  · rintro ⟨p,hp⟩
    obtain ⟨y,_,hy'⟩ := (h.region_iff hp.1 (hr _ hp.1)).mp hp
    exact ⟨y,hy'⟩
  rintro ⟨x,hx⟩
  exact ⟨x,(h.region_iff hx.1 (hr _ hx.1)).mpr ⟨x,mem_arc a b hx.1,hx⟩⟩

theorem System.singular_iff (h : System B I a b u)
    (hr : ∀ x ∈ B, arcRank a b B x = 2) :
    Regime.I.holds a b B ↔ ∀ x ∈ B, ∀ y ∈ arc a b B x, disc (gram a b y - gram a b x) = 0 := by
  have he (ε : ℝ) := h.region_nonempty (ε := ε) hr
  constructor
  · rintro ⟨hp,hm,_⟩ x hx y hy
    by_contra hn
    rcases lt_or_gt_of_ne hn with hl|hg
    · exact hm ((he (-1)).mp ⟨x,hx,y,hy,by simpa⟩)
    exact hp ((he 1).mp ⟨x,hx,y,hy,by simpa⟩)
  intro hd
  have hh (ε : ℝ) : ¬ (side a b B ε).Nonempty := by
    rw [← he]
    rintro ⟨x,hx,y,hy,hn⟩
    simp [hd x hx y hy] at hn
  exact ⟨hh 1,hh (-1),by simp [wall_eq,not_nonempty_iff_eq_empty.mp (hh 1),
    not_nonempty_iff_eq_empty.mp (hh (-1))]⟩

end Snapshot
end Heat.Flows
