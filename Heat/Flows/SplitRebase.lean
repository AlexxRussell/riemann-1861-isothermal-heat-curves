module

public import Heat.Flows.SplitPlane
public import Heat.Flows.Mix
public import Heat.Flows.PlaneShift

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Split
open Quadratic Thermal Bivariate
open scoped ContDiff

open FiniteHeat

variable {B : Set Point} {I : Set ℝ} {f g : Scalar} {u : ℝ → Scalar} {E : Point → Point → Prop}
    {a b : ℝ → ℝ} {c d k s : ℝ} {W V : ℝ → ℝ → ℝ}

variable {h l : Scalar} {m n p q j : ℝ}


lemma transfer (he : Six.Pencil.Fits B f g E)
    (hh : ∀ x ∈ B, fibre f g B x = fibre h l B x) : Six.Pencil.Fits B h l E := by
  constructor
  · intro x hx y hy hxy
    apply he.lower x hx y hy
    change y ∈ connectedComponentIn (fibre f g B x) x
    rw [hh x hx]
    exact hxy
  intro x hx y hy hxy
  have hm : x ∈ fibre f g B y := ⟨hx,pair_eq_iff.mp (he.upper x hx y hy hxy)⟩
  rw [hh y hy] at hm
  exact pair_eq_iff.mpr hm.2

lemma mixed_data (hf : OfDegreeTwo f c) (hg : OfDegreeTwo g d) (m n k s : ℝ)
    (he : m*c+n*d = s) : OfDegreeTwo (mix f g m n k) s := by
  refine ⟨mix.smooth hf.smooth hg.smooth,fun x => ?_,fun x y => ?_⟩
  · exact (lap_affine (hf.smooth.contDiffAt (x := x)) hg.smooth.contDiffAt m n k).trans
      (by rw [hf.lap,hg.lap,he])
  obtain ⟨a,ha⟩ := hf.segment x y
  obtain ⟨b,hb⟩ := hg.segment x y
  refine ⟨m*a+n*b,fun t => ?_⟩
  unfold mix
  rw [ha,hb]
  ring

lemma mixed_gram (hf : OfDegreeTwo f c) (hg : OfDegreeTwo g d) (x : Point) :
    gram (mix f g m n k) (mix f g p q j) x = gramAction m n p q (gram f g x) :=
  gram_transform (mix.grad hf.smooth hg.smooth _) (mix.grad hf.smooth hg.smooth _)

lemma rebase (hf : OfDegreeTwo f c) (hg : OfDegreeTwo g d)
    (hr : ∀ z ∈ B, regular f g z) (hv : ∀ z ∈ B, globalRank f g B z = 2)
    (he : Six.Pencil.Fits B f g E) (k j : ℝ) (hne : m*q-n*p ≠ 0) :
    let h := mix f g m n k
    let l := mix f g p q j
    (∀ z ∈ B, regular h l z) ∧ (∀ z ∈ B, globalRank h l B z = 2) ∧ Six.Pencil.Fits B h l E :=
  ⟨fun _ hz => (mix.reg hf.smooth hg.smooth hne).mpr (hr _ hz),
    fun _ hz => (mix.ranks hf.smooth hg.smooth hne).2.trans (hv _ hz),
    transfer he (fun _ _ => (mix.same_fibre hne).symm)⟩

lemma shifted {sq : Bool} (hc : Convex ℝ B) (hh : ContDiff ℝ 2 h)
    (hr : ∀ z ∈ B, regular (P.first sq) (P.second h p q d) z)
    (he : Six.Pencil.Fits B (P.first sq) (P.second h p q d) E) :
    (∀ z ∈ B, regular P.axis h z) ∧ Six.Pencil.Fits B P.axis h E := by
  have hd (z) (hz : z ∈ B) := (P.reg_iff hh).mp (hr _ hz)
  exact ⟨fun _ hz => (hd _ hz).2,transfer he (fun _ hx =>
    P.same_fibre hc.isPreconnected hx (fun _ hz => (hd _ hz).1))⟩

end Split
end Heat.Flows
