module

public import Heat.Flows.JetLift

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace JetSpace
open Thermal FiniteHeat Snapshot TopologicalSpace

variable {B : Set Point} {I : Set ℝ} {E : Point → Point → Prop} {u : ℝ → Scalar}
    {x : Point} {t : ℝ} {ho : IsOpen B} {hi : IsOpen I}

open Avoid

variable {a b : Scalar} {p v : Point} {d k : ℕ}


/-- Lift a local chart of the projective tangent bundle to physical
space. Nearby points and directions have representatives in the image
of every neighbourhood of the chosen parameter. -/
theorem local_chart (h : Chart B a b) (hp : p ∈ B) (hv : Fixed.direction a b p v) :
    ∃ (L D : Point → Point) (z : Point),
      represents a b p v (L z) (D z) ∧ (∀ᶠ w in 𝓝 z, Regular B a b L D w) ∧
      ∀ U ∈ 𝓝 z, ∀ᶠ y : Point × Point in 𝓝 (p,v),
        ∃ w ∈ U, represents a b y.1 y.2 (L w) (D w) := by
  obtain ⟨S,hs,hd,he,_⟩ := arc_section h.dom hp (h.left _ hp) (h.right _ hp) (h.reg _ hp)
  have hb : S (pair a b p) ∈ B := by rwa [hs]
  obtain ⟨e,f,hg,hf,hn,hj⟩ := slope _ (Fixed.direction_iff.mp hv)
  let L := S ∘ base
  let D (w : Point) := fderiv ℝ S (base w) (e (w 2))
  let η (y : Point × Point) := join (pair a b y.1) (f (Fixed.projection a b y.1 y.2))
  have hw : ContinuousAt (fun y : Point × Point => pair a b y.1) (p,v) :=
    (pair_continuous (h.left _ hp).continuousAt (h.right _ hp).continuousAt).comp
      (f := Prod.fst) (x := (p,v)) continuousAt_fst
  have hx := project_cont h hp v
  have hη : ContinuousAt η (p,v) := join_cont.continuousAt.comp
    (f := fun y : Point × Point => (pair a b y.1,f (Fixed.projection a b y.1 y.2)))
    (x := (p,v)) (hw.prodMk (hf.comp (f := fun y : Point × Point =>
      Fixed.projection a b y.1 y.2) (x := (p,v)) hx))
  have hh : ∀ᶠ y : Point × Point in 𝓝 (p,v), represents a b y.1 y.2 (L (η y)) (D (η y)) := by
    have hb' := hd.continuousAt.eventually (h.dom.mem_nhds hb)
    filter_upwards [hw.eventually hb',hw.eventually (hd.eventually (by decide)),
      hw.eventually (eventually_eventually_nhds.mpr he),hx.eventually hj] with y hm h₁ h₂ h₃
    unfold represents L D η
    simp only [Function.comp_apply,base_join]
    rw [lift_projection h hm h₁ h₂]
    exact ⟨h₂.self_of_nhds,h₃⟩
  exact ⟨L,D,η (p,v),hh.self_of_nhds,lifted h hb hd he hg hn _,fun U hu =>
    (hh.and (show ∀ᶠ y in 𝓝 (p,v), η y ∈ U from hη hu)).mono fun y hy => ⟨η y,hy.2,hy.1⟩⟩

end JetSpace
end Heat.Flows
