module

public import Heat.Helmholtz.Shape

@[expose] public section

/-! Real analytic unit principal fields in the simple-curvature locus. -/

noncomputable section
namespace Heat.Helmholtz
open Flows Real Matrix Set Filter MeasureTheory
open scoped Topology ContDiff

variable {a p q : Scalar} {x u : Point} {U V : Point → Point}

def larger (a : Scalar) (x : Point) := (mean a x + √(gap a x)) / 2

def smaller (a : Scalar) (x : Point) := (mean a x - √(gap a x)) / 2

def principalPart (a : Scalar) (u : Point) (x : Point) :=
  shape a x u - smaller a x • proj (normalField a x) u

structure Principal (a : Scalar) (U V : Point → Point) (p q : Scalar) (x : Point) : Prop where
  sheet : Sheet a x
  left : AnalyticAt ℝ U x
  right : AnalyticAt ℝ V x
  large : Depends a p x
  small : Depends a q x
  distinct : p x ≠ q x
  frame : ∀ᶠ y in 𝓝 x, Frame3 (U y) (V y) (normalField a y) ∧
    shape a y (U y) = p y • U y ∧ shape a y (V y) = q y • V y

namespace Sheet
variable (h : Sheet a x)
include h

lemma roots (hg : gap a x ≠ 0) :
    Depends a (larger a) x ∧ Depends a (smaller a) x ∧ larger a x ≠ smaller a x ∧
      mean a x = larger a x + smaller a x ∧
      (mean a x ^ 2 - spanSq a x) / 2 = larger a x * smaller a x := by
  have hs := h.gap_basic.sqrt hg
  have h₁ := (h.mean_basic.add hs).div (Depends.const a 2 x) (by norm_num)
  have h₂ := (h.mean_basic.sub hs).div (Depends.const a 2 x) (by norm_num)
  refine ⟨h₁,h₂,?_,?_,?_⟩
  · unfold larger smaller
    have hp := sqrt_pos.mpr (h.gap_nonneg.lt_of_ne hg.symm)
    linarith
  · unfold larger smaller
    ring
  have he := sq_sqrt h.gap_nonneg
  unfold larger smaller
  unfold gap at he ⊢
  linear_combination he / 4

lemma principal_exists (hg : gap a x ≠ 0) : ∃ u : Point, principalPart a u x ≠ 0 := by
  by_contra! h₀
  obtain ⟨u,v,F⟩ := Frame3.exists h.unit
  have he (w : Point) (hw : w ⬝ᵥ normalField a x = 0) :
      shape a x w = smaller a x • w := by
    simpa only [principalPart,proj,hw,zero_smul,sub_zero,sub_eq_zero] using h₀ w
  have hh := h.frame_mean F
  rw [he u F.un,he v F.vn,smul_dotProduct,smul_dotProduct,
    smul_eq_mul,smul_eq_mul,F.uu,F.vv] at hh
  obtain ⟨_,_,hne,hm,_⟩ := h.roots hg
  exact hne (by linarith)

lemma principal_perp (u : Point) : principalPart a u x ⬝ᵥ normalField a x = 0 := by
  simp only [principalPart,proj,sub_dotProduct,smul_dotProduct,h.shape_perp,h.unit,smul_eq_mul]
  ring

lemma principal_eq (hg : gap a x ≠ 0) (u : Point) :
    shape a x (principalPart a u x) = larger a x • principalPart a u x := by
  obtain ⟨_,_,_,hm,hd⟩ := h.roots hg
  have he : shape a x (proj (normalField a x) u) = shape a x u := by
    rw [proj,map_sub,map_smul,h.shape_normal,smul_zero,sub_zero]
  rw [principalPart,map_sub,map_smul,he,h.characteristic,hd,hm]
  funext i
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma principal_analytic (hg : gap a x ≠ 0) (u : Point) :
    AnalyticAt ℝ (principalPart a u) x := by
  have hs := (h.roots hg).2.1.ana
  have hu : AnalyticAt ℝ (fun _ : Point => u) x := analyticAt_const
  exact anaSub (anaD h.anaN u) (anaSmul hs (anaSub hu (anaSmul (anaDot hu h.anaN) h.anaN)))

lemma principal_frame (hg : gap a x ≠ 0) (hu : principalPart a u x ≠ 0) :
    let w := normalize (principalPart a u x)
    let v := normalField a x ⨯₃ w
    Frame3 w v (normalField a x) ∧ shape a x w = larger a x • w ∧
      shape a x v = smaller a x • v := by
  have hp : normalize (principalPart a u x) ⬝ᵥ normalField a x = 0 := by
    rw [normalize,smul_dotProduct,h.principal_perp,smul_zero]
  have F := Frame3.make h.unit (unit_normalize hu) hp
  have he : shape a x (normalize (principalPart a u x)) =
      larger a x • normalize (principalPart a u x) := by
    rw [normalize,map_smul,h.principal_eq hg,smul_comm]
  refine ⟨F,he,?_⟩
  have hm := (h.roots hg).2.2.2.1
  simpa only [hm,add_sub_cancel_left] using h.frame_second F he

theorem principal_fields (hg : gap a x ≠ 0) :
    ∃ U V, Principal a U V (larger a) (smaller a) x := by
  obtain ⟨u,hu⟩ := h.principal_exists hg
  have ha := h.principal_analytic hg u
  have hb := anaNormalize ha hu
  obtain ⟨hp,hq,hne,_⟩ := h.roots hg
  refine ⟨_,_,h,hb,anaCross h.anaN hb,hp,hq,hne,?_⟩
  filter_upwards [h.near,h.gap_basic.ana.continuousAt.eventually_ne hg,
    ha.continuousAt.eventually_ne hu] with y hy hy' hy''
  exact hy.principal_frame hy' hy''

end Sheet

lemma Principal.near (h : Principal a U V p q x) : ∀ᶠ y in 𝓝 x, Principal a U V p q y := by
  have hn := (anaSub h.large.ana h.small.ana).continuousAt.eventually_ne (sub_ne_zero.mpr h.distinct)
  filter_upwards [h.sheet.near,h.left.eventually_analyticAt,h.right.eventually_analyticAt,
    h.large.near,h.small.near,hn,eventually_eventually_nhds.mpr h.frame]
    with y hy hu hv hp hq hne hf
  exact ⟨hy,hu,hv,hp,hq,sub_ne_zero.mp hne,hf⟩

end Heat.Helmholtz
