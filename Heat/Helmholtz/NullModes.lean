module

public import Heat.Helmholtz.NullComplex
public import Heat.Helmholtz.NullScaleMode

@[expose] public section

/-! The holomorphic product modes satisfy the two null and both Wirtinger identities. -/

noncomputable section
namespace Heat.Helmholtz.Null
open Flows Real Matrix Set Filter
open scoped Topology ContDiff Matrix


open Complex
open scoped ComplexConjugate
open Bivariate (step step_analytic step_second)


open Hol

variable {x : Point} {a b c : Scalar} {B : Set Point} {α β d γ : ℝ} {h : ℂ → ℂ}

def factor (α β d : ℝ) (x : Point) : ℂ := I*d*((weight (α-β) x : ℝ) : ℂ)

lemma factor_analytic (α β d : ℝ) (x : Point) : AnalyticAt ℝ (factor α β d) x :=
  analyticAt_const.mul ((ofRealCLM.analyticAt _).comp (weight_analytic _ _))

lemma height_flat {f : Point → ℂ} (hf : AnalyticAt ℝ f x) (he : ∀ y, y 2 = x 2 → f y = f x)
    (u : Point) (hu : u 2 = 0) : D u f x = 0 := by
  have hh := D_line u hf
  have hn : (fun t : ℝ => f (x+t • u)) = fun _ => f x :=
    funext fun _ => he _ (by simp [hu])
  rw [hn] at hh
  exact hh.unique (hasDerivAt_const _ _)

lemma factor_flat (α β d : ℝ) (x : Point) : E' (factor α β d) x = 0 := by
  have hh := height_flat (factor_analytic α β d x)
    (fun _ hy => by simp [factor,weight,hy])
  rw [E',hh _ (by simp [axis]),hh _ (by simp [axis])]
  ring

lemma conjugate_flat (α β d : ℝ) (x : Point) :
    wirtinger (fun z => conj (factor α β d z)) x = 0 := by
  have hf : AnalyticAt ℝ (fun z => conj (factor α β d z)) x :=
    (conjCLE.toContinuousLinearMap.analyticAt _).comp (factor_analytic _ _ _ _)
  have hh := height_flat hf (fun _ hy => by simp [factor,weight,hy])
  rw [wirtinger,hh _ (by simp [axis]),hh _ (by simp [axis])]
  ring

lemma Form.horizontal_ne (hf : Form B a b c α β d γ h) (ho : IsOpen B) (hx : x ∈ B) :
    E a x ≠ 0 := by
  have he : a =ᶠ[𝓝 x] firstMode α h := (ho.eventually_mem hx).mono hf.first
  have ha : E a x = E (firstMode α h) x := by rw [E,E,D_congr _ he,D_congr _ he]
  rw [ha,E_first (hf.analytic _ hx)]
  exact mul_ne_zero (ofReal_ne_zero.mpr (Real.exp_ne_zero _)) (by simpa using hf.regular _ hx)

lemma Form.mode_ratio (hf : Form B a b c α β d γ h) (ho : IsOpen B) (hx : x ∈ B) :
    E b x = Null.factor α β d x * E a x := by
  have he : a =ᶠ[𝓝 x] firstMode α h := (ho.eventually_mem hx).mono hf.first
  have hh : b =ᶠ[𝓝 x] fun y => d*secondMode β h y := (ho.eventually_mem hx).mono hf.second
  have ha : E a x = E (firstMode α h) x := by rw [E,E,D_congr _ he,D_congr _ he]
  have hm := hf.analytic _ hx
  have hw : Real.exp (β*x 2) = weight (α-β) x * Real.exp (α*x 2) := by
    rw [weight,← Real.exp_add]
    congr 1
    ring
  rw [E_real_scale (mode_analytic imCLM β hm) hh,ha,E_first hm,E_second hm,Null.factor,hw]
  push_cast
  ring

lemma Form.second_ratio (hf : Form B a b c α β d γ h) (ho : IsOpen B) (hx : x ∈ B) :
    E₂ b x = Null.factor α β d x * E₂ a x := by
  have he : E b =ᶠ[𝓝 x] fun y => Null.factor α β d y * E a y :=
    (ho.eventually_mem hx).mono (fun _ hy => hf.mode_ratio ho hy)
  have ht := hf.triple ho
  have ha := Reg.eigen_analytic ho ht.first _ hx
  have hb := Reg.eigen_analytic ho ht.second _ hx
  rw [← E'_E hb,E'_congr he,E'_mul (factor_analytic ..) (E_analytic ha) (factor_flat ..),E'_E ha]

lemma Form.wirtinger (hf : Form B a b c α β d γ h) (ho : IsOpen B) (hx : x ∈ B) :
    Null.wirtinger (slope a b) x = 0 := by
  have he : slope a b =ᶠ[𝓝 x] fun y => conj (Null.factor α β d y) := by
    filter_upwards [ho.eventually_mem hx] with y hy
    rw [slope,hf.mode_ratio ho hy,map_mul,mul_div_cancel_right₀ _ (by simpa using hf.horizontal_ne ho hy)]
  rw [Null.wirtinger,D_congr _ he,D_congr _ he]
  exact conjugate_flat ..

end Heat.Helmholtz.Null
