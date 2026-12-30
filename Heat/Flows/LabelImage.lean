module

public import Heat.Flows.ProjectedPath
public import Heat.Flows.Descent
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Quadratic
open scoped unitInterval

variable {B : Set Point} {f g : Scalar} {a b : ℝ}

def labelsTo (B : Set Point) (h : Continuous (pair f g)) : C(↥B,↥(pair f g '' B)) where
  toFun x := ⟨pair f g x,mem_image_of_mem _ x.property⟩
  continuous_toFun := (h.comp continuous_subtypeVal).subtype_mk _

lemma local_lifting (ho : IsOpen B) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hr : ∀ x ∈ B, regular f g x) (h : Continuous (pair f g)) :
    ProjectedPath.LocallyLifts (labelsTo B h) := by
  rintro ⟨y,p,hp,rfl⟩
  obtain ⟨s,he,hs,hinv,_⟩ := arc_section ho hp hf.contDiffAt hg.contDiffAt (hr p hp)
  have hv : ∀ᶠ z in 𝓝 (pair f g p), s z ∈ B :=
    hs.continuousAt.eventually (ho.mem_nhds (he.symm ▸ hp))
  obtain ⟨V,hV,hopen,hm⟩ := mem_nhds_iff.mp ((hinv.and hv).and (hs.eventually (by decide)))
  refine ⟨Subtype.val ⁻¹' V,hopen.preimage continuous_subtypeVal,hm,?_⟩
  intro a b γ hγ
  let w (t : I) : Labels := γ t
  have hw : Continuous w := continuous_subtypeVal.comp γ.continuous
  have hx (t : I) := hV (show w t ∈ V from hγ (mem_range_self t))
  let l (t : I) : B := ⟨s (w t),(hx t).1.2⟩
  have hc : Continuous (s ∘ w) :=
    continuous_iff_continuousAt.mpr (fun t => (hx t).2.continuousAt.comp hw.continuousAt)
  have hq (t : I) : labelsTo B h (l t) = γ t := Subtype.ext (hx t).1.1
  let δ : Path (l 0) (l 1) := ⟨⟨l,hc.subtype_mk _⟩,rfl,rfl⟩
  refine ⟨l 0,l 1,(hq 0).trans γ.source |>.symm,(hq 1).trans γ.target |>.symm,δ,?_⟩
  have hh : ((δ.map (labelsTo B h).continuous).cast ((hq 0).trans γ.source).symm
      ((hq 1).trans γ.target).symm) = γ := by
    ext t i
    exact congrFun (congrArg Subtype.val (hq t)) i
  rw [hh]

lemma midpoint_join (hc : Convex ℝ B) (x y : B) :
    ∃ (m : B) (p : Path x m) (r : Path y m),
      ∀ t : I, (p t : Point) = chord x y ((t:ℝ)/2) ∧
        (r t : Point) = chord y x ((t:ℝ)/2) := by
  have ht (t : I) : (t:ℝ)/2 ∈ Icc (0:ℝ) 1 :=
    ⟨by linarith [t.property.1],by linarith [t.property.2]⟩
  let s (x y : B) (t : I) : B :=
    ⟨chord x y ((t:ℝ)/2),in_chord hc x.property y.property (ht t)⟩
  have hs (x y : B) : Continuous (s x y) := by
    have h : Continuous (chord x y) :=
      continuous_iff_continuousAt.mpr fun t => (chord_analytic x y t).continuousAt
    exact (h.comp (continuous_subtypeVal.div_const 2)).subtype_mk _
  have he (x y : B) : s x y 0 = x := Subtype.ext (by simp [s,chord])
  have hmid : s y x 1 = s x y 1 := Subtype.ext (chord_mid y x)
  exact ⟨s x y 1,⟨⟨s x y,hs x y⟩,he x y,rfl⟩,⟨⟨s y x,hs y x⟩,he y x,hmid⟩,
    fun _ => ⟨rfl,rfl⟩⟩


lemma connects_sheets (hc : Convex ℝ B) (hf : OfDegreeTwo f a) (hg : OfDegreeTwo g b)
    (h : Continuous (pair f g)) : ProjectedPath.Bridges (labelsTo B h) := by
  intro z x y hx hy
  obtain ⟨m,p,r,he⟩ := midpoint_join hc x y
  let q := labelsTo B h
  have hxy : pair f g x = pair f g y := congrArg Subtype.val (hx.symm.trans hy)
  obtain ⟨he₁,he₂⟩ := pair_eq_iff.mp hxy
  have hpr : (p.map q.continuous).cast hx rfl = (r.map q.continuous).cast hy rfl := by
    ext t i
    change pair f g (p t) i = pair f g (r t) i
    rw [(he t).1,(he t).2]
    exact congrFun (pair_eq_iff.mpr ⟨chord_same hf he₁ _,chord_same hg he₂ _⟩) i
  refine ⟨p.trans r.symm,?_⟩
  rw [Path.map_trans,← Path.map_symm,Path.cast_trans _ _ hx rfl hy,Path.cast_symm]
  rw [show (p.map (labelsTo B h).continuous).cast hx rfl =
    (r.map (labelsTo B h).continuous).cast hy rfl from hpr]
  exact Path.Homotopic.trans_symm _

/-- Every regular quadratic image of a nonempty open convex set is
simply connected. In particular this covers both complex-label
models, even if a single fibre meets the ball on several sheets. -/
theorem simply_connected_image (ho : IsOpen B) (hc : Convex ℝ B) (hn : B.Nonempty)
    (hf : OfDegreeTwo f a) (hg : OfDegreeTwo g b) (hr : ∀ p ∈ B, regular f g p) :
    IsSimplyConnected (pair f g '' B) := by
  have h : Continuous (pair f g) := continuous_iff_continuousAt.mpr
    fun _ => pair_continuous hf.smooth.continuous.continuousAt hg.smooth.continuous.continuousAt
  let : ContractibleSpace B := hc.contractibleSpace hn
  let : PathConnectedSpace ↥(pair f g '' B) :=
    isPathConnected_iff_pathConnectedSpace.mp ((hc.isPathConnected hn).image h)
  exact ProjectedPath.simply_connected (connects_sheets hc hf hg h)
    (local_lifting ho hf.smooth hg.smooth hr h)


theorem complex_image (ho : IsOpen B) (hc : Convex ℝ B) (hn : B.Nonempty)
    (hf : OfDegreeTwo f a) (hg : OfDegreeTwo g b) (hr : ∀ p ∈ B, regular f g p) :
    IsSimplyConnected ((fun p => (f p : ℂ) + g p * Complex.I) '' B) := by
  let e : Labels ≃ₜ ℂ := Homeomorph.finTwoArrow.trans Complex.equivRealProdCLM.symm.toHomeomorph
  have hh := e.isSimplyConnected_image.mpr (simply_connected_image ho hc hn hf hg hr)
  rw [image_image] at hh
  have he : (fun x => e (pair f g x)) = fun p => (f p : ℂ) + g p * Complex.I :=
    funext fun p => Complex.equivRealProdCLM_symm_apply (f p,g p)
  rwa [he] at hh

end Quadratic
end Heat.Flows
