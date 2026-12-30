module

public import Heat.Helmholtz.Triad
public import Heat.Helmholtz.HorizontalDegree

@[expose] public section

/-! Normalize vertical differentiation by the change of the
horizontal squared length. -/

noncomputable section
namespace Heat.Helmholtz.Fiber
open Flows Real Matrix Set Filter MeasureTheory
open scoped Topology ContDiff


def along (V : Field3) (s : Scalar) (x : Point) := (adv V s x)⁻¹ • V x

variable {x : Point} {V X : Field3} {s : Scalar}

lemma analytic_along (hv : AnalyticAt ℝ V x) (hs : AnalyticAt ℝ s x)
    (hn : adv V s x ≠ 0) : AnalyticAt ℝ (along V s) x :=
  anaSmul ((anaAdv hv hs).inv hn) hv

lemma adv_along (V : Field3) (s f : Scalar) (x : Point) :
    adv (along V s) f x = (adv V s x)⁻¹ * adv V f x :=
  D_vec_smul _ _ _ _

lemma along_unit (hv : AnalyticAt ℝ V x) (hs : AnalyticAt ℝ s x)
    (hn : adv V s x ≠ 0) : adv (along V s) s =ᶠ[𝓝 x] 1 := by
  filter_upwards [(anaAdv hv hs).continuousAt.eventually_ne hn] with y hy
  exact (adv_along V s s y).trans (inv_mul_cancel₀ hy)

lemma bracket_along (hv : AnalyticAt ℝ V x) (hs : AnalyticAt ℝ s x)
    (hn : adv V s x ≠ 0) (hh : ∃ r : ℝ, bracket V X x = r • V x) :
    ∃ r : ℝ, bracket (along V s) X x = r • V x := by
  obtain ⟨r,hr⟩ := hh
  let d := fun y => (adv V s y)⁻¹
  have hd : AnalyticAt ℝ d x := (anaAdv hv hs).inv hn
  refine ⟨d x*r-D (X x) d x,?_⟩
  change D (d x • V x) X x - D (X x) (fun y => d y • V y) x = _
  rw [D_vec_smul,D_smul _ hd hv,sub_add_eq_sub_sub,sub_right_comm,← smul_sub]
  change d x • bracket V X x - _ = _
  rw [hr,smul_smul,sub_smul]

lemma normalize (hv : AnalyticAt ℝ V x) (hx : AnalyticAt ℝ X x)
    (hs : AnalyticAt ℝ s x) (hn : adv V s x ≠ 0)
    (hh : ∀ᶠ y in 𝓝 x, ∃ r : ℝ, bracket V X y = r • V y) :
    Horizontal (along V s) X s x := by
  have hu := along_unit hv hs hn
  refine ⟨analytic_along hv hs hn,hx,hs,hu,?_⟩
  filter_upwards [hv.eventually_analyticAt,hx.eventually_analyticAt,hs.eventually_analyticAt,
    (anaAdv hv hs).continuousAt.eventually_ne hn,hh,adv_congr X hu] with y hy hxy hsy hny hhy hdy
  obtain ⟨r,hr⟩ := bracket_along hy hsy hny hhy
  have he := adv_comm (analytic_along hy hsy hny) hxy hsy
  rw [hr,D_vec_smul,smul_eq_mul,hdy,show adv X (1:Scalar) y = 0 from D_const _ _ _,sub_zero] at he
  rw [hr,he,along,smul_smul]
  change _ = (r * adv V s y * (adv V s y)⁻¹) • _
  rw [mul_assoc,mul_inv_cancel₀ hny,mul_one]

lemma Basic.rescale {f : Scalar} (h : Basic V x f) (s : Scalar) :
    Basic (along V s) x f := by
  refine ⟨h.ana,?_⟩
  filter_upwards [h.near] with y hy
  rw [adv_along,hy.zero,mul_zero]
  rfl

end Heat.Helmholtz.Fiber
