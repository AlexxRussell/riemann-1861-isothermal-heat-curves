module

public import Heat.Helmholtz.NullComplex
public import Heat.Helmholtz.CubicForms

@[expose] public section

/-! The cubic has a holomorphic horizontal slope with nonzero Wirtinger derivative. -/

noncomputable section
namespace Heat.Helmholtz.Null
open Flows Real Matrix Set Filter
open scoped Topology ContDiff Matrix


open Complex
open scoped ComplexConjugate
open Bivariate (step step_analytic step_second)


open Hol Hol.Cube

variable {x : Point} {h : ℂ → ℂ} {c : ℝ}

def cubicSlope (h : ℂ → ℂ) (x : Point) :=
  2 * (Real.exp (x 2) : ℂ) * h (Hol.proj x)

lemma cubicSlope_analytic (ha : AnalyticAt ℂ h (Hol.proj x)) : AnalyticAt ℝ (cubicSlope h) x := by
  have hz : AnalyticAt ℝ (fun x : Point => x 2) x :=
    (ContinuousLinearMap.proj 2 : Point →L[ℝ] ℝ).analyticAt _
  exact (analyticAt_const.mul ((ofRealCLM.analyticAt _).comp hz.rexp')).mul
    ((ha.restrictScalars (𝕜:=ℝ)).comp (analytic_proj x))

lemma cubicSlope_dir (ha : AnalyticAt ℂ h (Hol.proj x)) (v : Point) (hv : v 2 = 0) :
    D v (cubicSlope h) x = 2 * (Real.exp (x 2) : ℂ) * (deriv h (Hol.proj x) * Hol.proj v) := by
  have he : (fun t : ℝ => cubicSlope h (x+t • v)) =
      fun t : ℝ => 2 * (Real.exp (x 2) : ℂ) * h (Hol.proj x + (t:ℂ)*Hol.proj v) := by
    funext t
    have hh : Hol.proj (x+t • v) = Hol.proj x + (t:ℂ)*Hol.proj v := by
      simp [Hol.proj]
      ring
    simp [cubicSlope,hh,hv]
  have hd := D_line v (cubicSlope_analytic ha)
  rw [he] at hd
  have hh : HasDerivAt (fun t : ℝ => Hol.proj x + (t:ℂ)*Hol.proj v) (Hol.proj v) 0 := by
    simpa using! (((hasDerivAt_id' (0:ℝ)).ofReal_comp.mul_const (Hol.proj v)).const_add (Hol.proj x))
  have hk : HasDerivAt h (deriv h (Hol.proj x)) (Hol.proj x+((0:ℝ):ℂ)*Hol.proj v) := by
    simpa using ha.differentiableAt.hasDerivAt
  have hf := hk.comp (h := fun t : ℝ => Hol.proj x+(t:ℂ)*Hol.proj v)
    0 hh
  exact hd.unique (hf.const_mul _)

lemma E_cubicSlope (ha : AnalyticAt ℂ h (Hol.proj x)) : E' (cubicSlope h) x = 0 := by
  rw [E',cubicSlope_dir ha _ (by simp [axis]),cubicSlope_dir ha _ (by simp [axis])]
  simp [Hol.proj,axis,mul_left_comm I,mul_assoc,I_mul_I]

lemma wirtinger_cubicSlope (ha : AnalyticAt ℂ h (Hol.proj x)) :
    wirtinger (cubicSlope h) x = 4 * (Real.exp (x 2) : ℂ) * deriv h (Hol.proj x) := by
  rw [wirtinger,cubicSlope_dir ha _ (by simp [axis]),cubicSlope_dir ha _ (by simp [axis])]
  simp [Hol.proj,axis,mul_left_comm I,mul_assoc,I_mul_I]
  ring

lemma cubic_ratio (c : ℝ) (ha : AnalyticAt ℂ h (Hol.proj x)) :
    E (inputB c h) x = conj (cubicSlope h x) * E (inputA h) x := by
  rw [inputA,inputB,E_first ha,E_first (second_analytic c ha),second_deriv c ha]
  simp only [cubicSlope,one_mul,two_mul (x 2),Real.exp_add,ofReal_mul,map_mul,map_ofNat,conj_ofReal]
  ring

lemma cubic_slope (c : ℝ) (ha : AnalyticAt ℂ h (Hol.proj x)) (hn : deriv h (Hol.proj x) ≠ 0) :
    slope (inputA h) (inputB c h) x = cubicSlope h x := by
  have hh : E (inputA h) x ≠ 0 := by
    rw [inputA,E_first ha]
    exact mul_ne_zero (ofReal_ne_zero.mpr (Real.exp_ne_zero _)) (by simpa using hn)
  rw [slope,cubic_ratio c ha,map_mul,starRingEnd_self_apply,mul_div_cancel_right₀ _ (by simpa using hh)]

lemma cubic_extra_ne (c : ℝ) (ha : AnalyticAt ℂ h (Hol.proj x)) (hn : deriv h (Hol.proj x) ≠ 0) :
    wirtinger (slope (inputA h) (inputB c h)) x ≠ 0 := by
  have he : slope (inputA h) (inputB c h) =ᶠ[𝓝 x] cubicSlope h := by
    filter_upwards [near_analytic ha, (analytic_proj x).continuousAt.eventually
      (ha.deriv.continuousAt.eventually_ne hn)] with y hy hy'
    exact cubic_slope c hy hy'
  rw [wirtinger,D_congr _ he,D_congr _ he,← wirtinger,wirtinger_cubicSlope ha]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr (Real.exp_ne_zero _))) hn

end Heat.Helmholtz.Null
