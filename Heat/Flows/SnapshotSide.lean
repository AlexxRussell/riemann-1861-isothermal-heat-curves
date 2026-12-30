module

public import Heat.Flows.SnapshotTangent

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Snapshot
open Heat.Helmholtz

variable {B U : Set Point} {I : Set ℝ} {a b f g c : Scalar} {p x : Point} {u : ℝ → Scalar}

/-- Pointwise sign of the tangential derivative, as opposed to the
secant test on an entire component. -/
def side (a b : Scalar) (B : Set Point) (ε : ℝ) : Set Point :=
  {x | x ∈ B ∧ 0 < ε * jetDisc a b x}

def wall (a b : Scalar) (B : Set Point) : Set Point :=
  {x | x ∈ B ∧ jetDisc a b x = 0}

variable {ε t s : ℝ}

lemma jetDisc_regular (h : jetDisc a b x ≠ 0) : regular a b x := by
  apply first_regular
  intro hz
  exact h (by simp [jetDisc,hz,disc])

lemma side_union (hx : x ∈ B) :
    x ∈ side a b B 1 ∪ side a b B (-1) ↔ jetDisc a b x ≠ 0 := by
  simp only [mem_union,side,mem_ofPred_eq,hx,true_and,one_mul,neg_mul,neg_pos]
  exact (ne_iff_lt_or_gt).symm.trans ne_comm

lemma side_disjoint (a b : Scalar) (B : Set Point) :
    Disjoint (side a b B 1) (side a b B (-1)) := by
  apply disjoint_left.mpr
  rintro x ⟨_,h⟩ ⟨_,h'⟩
  linarith

lemma wall_eq (a b : Scalar) (B : Set Point) :
    wall a b B = B \ (side a b B 1 ∪ side a b B (-1)) := by
  ext x
  constructor
  · rintro ⟨hx,he⟩
    exact ⟨hx,fun hs => (side_union hx).mp hs he⟩
  rintro ⟨hx,hs⟩
  exact ⟨hx,of_not_not (fun hf => hs ((side_union hx).mpr hf))⟩

lemma System.side_change (h : System B I a b u) (ht : t ∈ I) (hs : s ∈ I)
    (hx : x ∈ B) (hr : regular (u t) (u s) x) :
    x ∈ side a b B ε ↔ 0 < ε * jetDisc (u t) (u s) x := by
  obtain ⟨r,v,w,k,hn,_,_,_,he⟩ := h.toChart.disc_change
    (h.smooth ht) (h.smooth hs) (h.basic t ht) (h.basic s hs) hx hr
  simp only [side,mem_ofPred_eq,hx,true_and,he]
  rw [mul_left_comm ε]
  exact (mul_pos_iff_of_pos_left (show 0 < (r*k-v*w)^4 by positivity)).symm

/-- The signed sets are unions of positivity sets of globally analytic
functions, one for each pair of times. -/
theorem System.side_iff (h : System B I a b u) (hx : x ∈ B) :
    x ∈ side a b B ε ↔ ∃ t ∈ I, ∃ s ∈ I, 0 < ε * jetDisc (u t) (u s) x := by
  constructor
  · intro hh
    obtain ⟨t,ht,s,hs,hr⟩ := spanning_pair (h.spans x hx)
    exact ⟨t,ht,s,hs,(h.side_change ht hs hx hr).mp hh⟩
  rintro ⟨t,ht,s,hs,hh⟩
  have hr := jetDisc_regular (right_ne_zero_of_mul (ne_of_gt hh))
  exact (h.side_change ht hs hx hr).mpr hh

theorem System.open_side (h : System B I a b u) (ε : ℝ) : IsOpen (side a b B ε) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have hm := hx.1
  obtain ⟨t,ht,s,hs,hh⟩ := (h.side_iff hm).mp hx
  have hc := (jetDisc_analytic (h.analytic _ ht) (h.analytic _ hs) x hm).continuousAt
  have hn := (show ContinuousAt (fun _ : Point => (0 : ℝ)) x from continuousAt_const).eventually_lt
    ((continuousAt_const (y := ε)).mul hc) hh
  filter_upwards [h.dom.mem_nhds hm,hn] with y hy hg
  exact (h.side_iff hy).mpr ⟨t,ht,s,hs,hg⟩


theorem System.dense_sides (h : System B I a b u)
    (hn : (side a b B 1 ∪ side a b B (-1)).Nonempty) :
    B ⊆ closure (side a b B 1 ∪ side a b B (-1)) := by
  obtain ⟨p,hp⟩ := hn
  have hm : p ∈ B := hp.elim (fun h' => h'.1) (fun h' => h'.1)
  have hn₀ := (side_union hm).mp hp
  obtain ⟨t,ht,s,hs,hr⟩ := spanning_pair (h.spans p hm)
  obtain ⟨r,v,w,k,hd,_,_,_,he⟩ := h.toChart.disc_change
    (h.smooth ht) (h.smooth hs) (h.basic t ht) (h.basic s hs) hm hr
  have hsnap : jetDisc (u t) (u s) p ≠ 0 := by
    rw [he]
    exact mul_ne_zero (pow_ne_zero _ hd) hn₀
  obtain ⟨U,_,hub,hdense,hnz⟩ := generic_nonzero h.dom h.conn
    (jetDisc_analytic (h.analytic _ ht) (h.analytic _ hs)) ⟨p,hm,hsnap⟩
  refine hdense.trans (closure_mono ?_)
  intro x hx
  have hz := hnz x hx
  have hr' := jetDisc_regular hz
  rcases lt_or_gt_of_ne hz with hneg | hpos
  · exact Or.inr ((h.side_change ht hs (hub hx) hr').mpr (by simpa))
  exact Or.inl ((h.side_change ht hs (hub hx) hr').mpr (by simpa))

theorem System.sign_boundary (h : System B I a b u)
    (hp : (side a b B 1).Nonempty) (hm : (side a b B (-1)).Nonempty) :
    (wall a b B).Nonempty := by
  rw [wall_eq]
  by_contra hn
  have hsub : B ⊆ side a b B 1 ∪ side a b B (-1) :=
    fun x hx => of_not_not fun hh => hn ⟨x,hx,hh⟩
  obtain ⟨x,hx⟩ := hp
  obtain ⟨y,hy⟩ := hm
  obtain ⟨z,_,hz,hz'⟩ := h.conn _ _ (h.open_side 1) (h.open_side (-1)) hsub
    ⟨x,hx.1,hx⟩ ⟨y,hy.1,hy⟩
  exact disjoint_left.mp (side_disjoint a b B) hz hz'

theorem System.wall_iff (h : System B I a b u) (hx : x ∈ B) :
    x ∈ wall a b B ↔ ∀ t ∈ I, ∀ s ∈ I, jetDisc (u t) (u s) x = 0 := by
  constructor
  · rintro ⟨_,hz⟩ t ht s hs
    by_contra hn
    obtain ⟨r,v,w,k,_,_,_,_,he⟩ := h.toChart.disc_change
      (h.smooth ht) (h.smooth hs) (h.basic t ht) (h.basic s hs) hx (jetDisc_regular hn)
    rw [he,hz,mul_zero] at hn
    exact hn rfl
  intro hz
  obtain ⟨t,ht,s,hs,hr⟩ := spanning_pair (h.spans x hx)
  obtain ⟨r,v,w,k,hd,_,_,_,he⟩ := h.toChart.disc_change
    (h.smooth ht) (h.smooth hs) (h.basic t ht) (h.basic s hs) hx hr
  rw [hz _ ht _ hs,eq_comm,mul_eq_zero] at he
  exact ⟨hx,he.resolve_left (pow_ne_zero _ hd)⟩

end Snapshot
end Heat.Flows
