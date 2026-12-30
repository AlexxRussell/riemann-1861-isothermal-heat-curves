module

public import Heat.Helmholtz.InverseSheet

@[expose] public section

/-! Generic seed conditions stated in terms of actual graph germs and the seven intrinsic rows. -/

noncomputable section
namespace Heat.Helmholtz.Invertible
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line hiding read

open ScalarJet (GA read lift solid cvanish)

open Conic Polynomial
open scoped Polynomial


variable {p : Point} {G : Fin 3 → germs p} {w : Direction} {c : ℂ}

lemma wr_scale (w : Direction) (c : ℂ) (m l : germs p) :
    wr (c • w) m l = c^3 * wr w m l := by
  simp only [wr,J_scale]
  ring

lemma ref_regular {m l : germs p} (hw : Isotropic w) (ht : wr w m l ≠ 0) :
    (bend m l).map (read p) ≠ 0 := by
  obtain ⟨s,c,_,rfl⟩ := hw.chart
  intro he
  apply ht
  rw [wr_scale,←bend_at,he,map_zero,mul_zero]

lemma det_first {m l : germs p} (h : Graph G m l) (w : Direction) :
    detC w G 0 1 2 = (axisC G ⬝ᵥ w)^3 * wr w m l := by
  rw [h.det,first_minor]
  rfl

structure Valid (s : Sheet G) : Prop where
  regular : ∃ w, Isotropic w ∧ detC w G 0 1 2 ≠ 0
  edge : ∀ z, Fails G (direction (some z)) → axisC G ⬝ᵥ direction (some z) ≠ 0
  roots : ∀ z, Fails G (direction (some z)) → ∃ w, Root s.m s.l z w

lemma Valid.bend_ne {s : Sheet G} (h : Valid s) :
    (bend s.m s.l).map (read p) ≠ 0 := by
  obtain ⟨w,hw,he⟩ := h.regular
  rw [det_first s.graph] at he
  exact ref_regular hw (right_ne_zero_of_mul he)

lemma Valid.leading_ne {s : Sheet G} (h : Valid s) :
    leading (Conic.roots G) ≠ 0 := by
  obtain ⟨w,hw,he⟩ := h.regular
  obtain ⟨t,c,_,rfl⟩ := hw.chart
  intro hz
  unfold leading at hz
  apply he
  rw [detC_scale,←spot_det,hz,map_zero,mul_zero]

def Qualified (T : Point → Point) (m l : Scalar) (p : Point) :=
  Nearby (rim T m l) p ∧ Persistent (run m l 0) (run m l 1) p

lemma qualified (T : Point → Point) (m l : Scalar) :
    ∀ᶠ p in residual Point, Qualified T m l p :=
  (nearby _).and (persistent _ _)

lemma qualify {m l : Scalar} {T : Point → Point}
    (s : Sheet G) (hm : AnalyticAt ℝ m p) (hl : AnalyticAt ℝ l p)
    (ht : AnalyticAt ℝ T p) (em : s.m = Null.atPoint hm) (el : s.l = Null.atPoint hl)
    (et : Conic.tangent G = pack ht)
    (hn : T p ≠ 0) (he : ∀ w, Isotropic w → axisC G ⬝ᵥ w = 0 →
      alongC w 1 (Conic.tangent G) ≠ 0)
    (hw : Isotropic w) (hv : axisC G ⬝ᵥ w ≠ 0) (hd : wr w s.m s.l ≠ 0)
    (h : Qualified T m l p) : Valid s := by
  have hf := ref_regular hw hd
  have hg := s.graph
  rw [em,el] at hf hg
  have edge (z : ℂ) (hz : Fails G (direction (some z))) :
      axisC G ⬝ᵥ direction (some z) ≠ 0 := by
    intro hh
    have hh' := s.visible (direction_isotropic (some z))
    rw [em,el] at hh'
    exact edge_rank hm hl ht hn hg et h.1 hf hh (he _ (direction_isotropic _) hh) hh' hz
  refine ⟨⟨w,hw,by rw [det_first s.graph]; exact mul_ne_zero (pow_ne_zero _ hv) hd⟩,edge,?_⟩
  intro z hz
  rw [em,el]
  have h0 : Tracks p (run m l 0) (bend (Null.atPoint hm) (Null.atPoint hl)) :=
    track_run hm hl 0 (by decide)
  have h1 := track_run hm hl 1 (by decide)
  obtain ⟨ha,hb⟩ := hz.inner hg (edge z hz)
  rw [h0.read_eq] at ha
  rw [h1.read_eq] at hb
  exact select h0 h1 h.2 hf ha hb

end Heat.Helmholtz.Invertible
