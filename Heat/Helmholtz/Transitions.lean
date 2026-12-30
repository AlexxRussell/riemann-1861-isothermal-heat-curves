module

public import Heat.Helmholtz.Planes
public import Heat.Helmholtz.Upper

@[expose] public section

/-! Continuation of a nonsingular label pair along its entire fibre arc.
The coefficients of the third gradient cannot change along the arc. If a
limit point of the arc were singular then the three gradients there would
be collinear, contradicting the assumed pointwise plane rank. -/

noncomputable section
namespace Heat.Helmholtz
open Flows Real Matrix Set Filter MeasureTheory
open scoped Topology ContDiff

variable {a b c : Scalar} {B : Set Point} {p : Point} {μ₁ μ₂ μ₃ r s : ℝ}

lemma gradient_profile (h : Triple B a b c μ₁ μ₂ μ₃) (ho : IsOpen B)
    (hp : p ∈ B) (hr : regular a b p)
    (he : gradient c p = r • gradient a p + s • gradient b p) :
    ∀ᶠ x in 𝓝 p, a x = a p → b x = b p →
      gradient c x = r • gradient a x + s • gradient b x := by
  obtain ⟨F,hF,hf⟩ := third_profile h ho hp hr
  have hd := hF.differentiableAt (by decide)
  have h₀ := (grad_congr hf).trans
    (grad_chain (Reg.eigen_analytic ho h.first p hp).differentiableAt
      (Reg.eigen_analytic ho h.second p hp).differentiableAt hd)
  obtain ⟨e₁',e₂'⟩ := unique_coefficients hr (he.symm.trans h₀)
  filter_upwards [ho.mem_nhds hp,eventually_eventually_nhds.mpr hf] with x hx he' ea eb
  have hp' : pair a b x = pair a b p := pair_eq_iff.mpr ⟨ea,eb⟩
  have hd' : DifferentiableAt ℝ F (pair a b x) := by rwa [hp']
  rw [grad_congr (a := c) (b := F ∘ pair a b) he',
    grad_chain (Reg.eigen_analytic ho h.first x hx).differentiableAt
      (Reg.eigen_analytic ho h.second x hx).differentiableAt hd',hp',e₁',e₂']

theorem gradient_transition (h : Triple B a b c μ₁ μ₂ μ₃) (ho : IsOpen B)
    (hp : p ∈ B) (he : gradient c p = r • gradient a p + s • gradient b p) :
    ∀ x ∈ arc a b B p, gradient c x = r • gradient a x + s • gradient b x := by
  let P (x : Point) := gradient c x = r • gradient a x + s • gradient b x
  refine propagate (P := P) isPreconnected_connectedComponentIn ?_ (mem_arc a b hp) he
  intro x hx
  have hm := (on_arc hx).1
  by_cases h₀ : P x
  · have hr := regular_of_dependence (h.rank x hm) h₀
    have hh := gradient_profile h ho hm hr h₀
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds hh,self_mem_nhdsWithin]
      with y hy hy'
    rw [arc_eq hx] at hy'
    exact iff_of_true h₀ (hy (on_arc hy').2.1 (on_arc hy').2.2)
  have ha := (anaGrad (Reg.eigen_analytic ho h.first x hm)).continuousAt
  have hb := (anaGrad (Reg.eigen_analytic ho h.second x hm)).continuousAt
  have hc := (anaGrad (Reg.eigen_analytic ho h.third x hm)).continuousAt
  have hd : ContinuousAt (fun y => gradient c y - (r • gradient a y + s • gradient b y)) x :=
    hc.sub ((ha.const_smul r).add (hb.const_smul s))
  have hn := hd.eventually_ne (sub_ne_zero.mpr h₀)
  exact eventually_nhdsWithin_of_eventually_nhds
    (hn.mono fun _ hy => iff_of_false h₀ (sub_ne_zero.mp hy))

theorem regular_arc (h : Triple B a b c μ₁ μ₂ μ₃) (ho : IsOpen B)
    (hp : p ∈ B) (hr : regular a b p) : RegularArc a b B p := by
  obtain ⟨_,_,h₀⟩ := coefficients (h.rank p hp) hr
  refine ⟨ho,hp,Reg.eigen_analytic ho h.first, Reg.eigen_analytic ho h.second,?_⟩
  exact fun x hx => regular_of_dependence (h.rank x (on_arc hx).1)
    (gradient_transition h ho hp h₀ x hx)

theorem arc_basic (h : Triple B a b c μ₁ μ₂ μ₃) (ho : IsOpen B)
    (hp : p ∈ B) (hr : regular a b p) : ∀ x ∈ arc a b B p, c x = c p := by
  have H := regular_arc h ho hp hr
  have hc := Reg.eigen_analytic ho h.third
  exact H.constant (f := c) (fun z hz => hc z (on_arc hz).1)
    (fun z hz => Z_third (hc z (on_arc hz).1) (h.rank z (on_arc hz).1) (H.reg z hz))

lemma regular_swap (hr : regular a b p) : regular b a p := by
  unfold regular
  rw [← cross_anticomm,ne_eq,neg_eq_zero]
  exact hr

lemma arc_swap (a b : Scalar) (B : Set Point) (p : Point) : arc a b B p = arc b a B p := by
  have he : fibre a b B p = fibre b a B p := by
    ext
    simp [fibre, and_comm]
  unfold arc
  rw [he]

theorem rank_swap (a b : Scalar) (B : Set Point) (p : Point) :
    arcRank a b B p = arcRank b a B p := by
  change rankOn a b (arc a b B p) = rankOn b a (arc b a B p)
  rw [arc_swap]
  exact rank_transform (r := 0) (s := 1) (u := 1) (v := 0) (by norm_num)
    (fun _ _ => by simp) (fun _ _ => by simp)

theorem same_arc (h : Triple B a b c μ₁ μ₂ μ₃) (ho : IsOpen B)
    (hp : p ∈ B) (hab : regular a b p) (hbc : regular b c p) :
    arc a b B p = arc b c B p := by
  have hc := arc_basic h ho hp hab
  have ha := arc_basic (rotateTriple h) ho hp hbc
  apply Subset.antisymm
  · apply isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_arc a b hp)
    exact fun x hx => ⟨(on_arc hx).1,(on_arc hx).2.2,hc x hx⟩
  · apply isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_arc b c hp)
    exact fun x hx => ⟨(on_arc hx).1,ha x hx,(on_arc hx).2.1⟩

theorem same_rank (h : Triple B a b c μ₁ μ₂ μ₃) (ho : IsOpen B)
    (hp : p ∈ B) (hab : regular a b p) (hbc : regular b c p) :
    arcRank a b B p = arcRank b c B p := by
  obtain ⟨r,s,hc⟩ := coefficients (h.rank p hp) hab
  have hb (x) : gradient b x = (0:ℝ) • gradient a x + (1:ℝ) • gradient b x := by simp
  have hd := ((regular_transform (hb p) hc).mp hbc).1
  change rankOn a b (arc a b B p) = rankOn b c (arc b c B p)
  rw [← same_arc h ho hp hab hbc]
  exact (rank_transform hd (fun x _ => hb x) (gradient_transition h ho hp hc)).symm

end Heat.Helmholtz
