module

public import Heat.Helmholtz.Resultant

@[expose] public section

/-! At an ordinary rank-two point the normalized intercept and
direction descend analytically to the label plane. -/

noncomputable section
namespace Heat.Helmholtz.Fiber
open Flows Real Matrix Set Filter MeasureTheory
open scoped Topology ContDiff


structure RegularLine (a b : Scalar) (x : Point) : Prop extends Submersion a b x where
  varying : first a b x 2 ≠ 0
  transverse : variation a b x ≠ 0
  line : ∀ᶠ y in 𝓝 x, wedge a b y = 0

structure NormalizedLine (a b : Scalar) (x : Point) (C D : Labels → Point) : Prop where
  submersion : Submersion a b x
  intercept : AnalyticAt ℝ C (pair a b x)
  direction : AnalyticAt ℝ D (pair a b x)
  positive : 0 < resultant (C (pair a b x)) (D (pair a b x))
  rate : Z a b (parameter a b) x ≠ 0
  normalized : ∀ᶠ z in 𝓝 (pair a b x), C z 2 = 0 ∧ D z 2 = 1
  formula : ∀ᶠ y in 𝓝 x, gram a b y =
    C (pair a b y) + parameter a b y • D (pair a b y)

namespace RegularLine

variable {a b : Scalar} {x : Point}

lemma near (h : RegularLine a b x) : ∀ᶠ y in 𝓝 x, RegularLine a b y := by
  have hf := anaFirst h.aa h.ab
  filter_upwards [h.toSubmersion.near,(anaCoord hf 2).continuousAt.eventually_ne h.varying,
    (anaCross h.aG hf).continuousAt.eventually_ne h.transverse,
    eventually_eventually_nhds.mpr h.line] with y a b c d
  exact ⟨a,b,c,d⟩

lemma slope_basic (h : RegularLine a b x) (i : Fin 3) :
    Basic (tangent a b) x (fun y => slope a b y i) := by
  have ha := anaFirst h.aa h.ab
  refine ⟨anaDiv (anaCoord ha i) (anaCoord ha 2) h.varying,?_⟩
  filter_upwards [h.near] with y hy
  exact fixed_ratio a b (anaFirst hy.aa hy.ab) hy.line.self_of_nhds hy.varying i

lemma Z_parameter (h : RegularLine a b x) : Z a b (parameter a b) x = first a b x 2 :=
  Z_coord a b h.aG 2

lemma offset_basic (h : RegularLine a b x) (i : Fin 3) :
    Basic (tangent a b) x (fun y => offset a b y i) := by
  have ha := (h.slope_basic i).ana
  refine ⟨anaSub (anaCoord h.aG i) (anaMul (anaCoord h.aG 2) ha),?_⟩
  filter_upwards [h.near] with y hy
  have hs := hy.slope_basic i
  change D (tangent a b y)
    (fun z => gram a b z i - parameter a b z * slope a b z i) y = 0
  have hi : D (tangent a b y) (fun z => gram a b z i) y = first a b y i :=
    Z_coord a b hy.aG i
  have hp : AnalyticAt ℝ (parameter a b) y := anaCoord hy.aG 2
  rw [D_sub _ (anaCoord hy.aG i) (anaMul hp hs.ana),D_mul _ hp hs.ana,hi,
    show D (tangent a b y) (parameter a b) y = first a b y 2 from hy.Z_parameter,
    show D (tangent a b y) (fun z => slope a b z i) y = 0 from hs.zero,mul_zero,add_zero,
    slope,ratio,mul_div_cancel₀ _ hy.varying,sub_self]

theorem normal (h : RegularLine a b x) : ∃ C D, NormalizedLine a b x C D := by
  obtain ⟨C,hC,hc⟩ := h.factor3 (A:=offset a b) h.offset_basic
  obtain ⟨D,hD,hd⟩ := h.factor3 (A:=slope a b) h.slope_basic
  refine ⟨C,D,h.toSubmersion,hC,hD,?_,h.Z_parameter.trans_ne h.varying,?_,?_⟩
  · simpa only [hc.eq_of_nhds,hd.eq_of_nhds,Function.comp_apply] using
      positive_resultant h.varying h.transverse
  · apply h.toSubmersion.recover
    filter_upwards [h.near,hc,hd] with y hy hyc hyd
    exact ⟨(congrFun hyc.symm 2).trans (offset_last hy.varying),
      (congrFun hyd.symm 2).trans (slope_last hy.varying)⟩
  filter_upwards [hc,hd] with y hyc hyd
  rw [gram_eq a b y,hyc,hyd]
  rfl

end RegularLine

end Heat.Helmholtz.Fiber
