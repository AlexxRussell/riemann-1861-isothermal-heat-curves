module

public import Heat.Helmholtz.NullLine

@[expose] public section

/-! Translation between complex line conditions and real germ equations. -/

noncomputable section
namespace Heat.Helmholtz.Null
open Flows Real Matrix Set Filter
open scoped Topology ContDiff Matrix


open Complex
open scoped ComplexConjugate
open Bivariate (step step_analytic step_second)


variable {o : Point} {a b c m n : Scalar} {f : Point → ℂ} {F : Labels → ℝ}

lemma null_ratio (a b : Scalar) (o : Point) (hn : E a o ≠ 0) :
    D (axis 0) b o = (slope a b o).re * D (axis 0) a o + (slope a b o).im * D (axis 1) a o ∧
    D (axis 1) b o = (slope a b o).re * D (axis 1) a o - (slope a b o).im * D (axis 0) a o := by
  have h : conj (E b o) = slope a b o * conj (E a o) :=
    (div_mul_cancel₀ _ (by simpa using hn : conj (E a o) ≠ 0)).symm
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp [E] at hr hi
  exact ⟨by linear_combination hr,by linear_combination -hi⟩

lemma germ_ratio (ha : AnalyticAt ℝ a o) (hb : AnalyticAt ℝ b o) (hn : E a o ≠ 0)
    (hs : AnalyticAt ℝ (slope a b) o) :
    Ratio (germ ha) (germ hb) (germ (re_ana hs)) (germ (im_ana hs)) := by
  constructor
  · by_contra! hh
    have hx : D (axis 0) a o = 0 :=
      ((germ_zero (anaD ha _)).mp ((dir_germ ha _).symm.trans hh.1)).self_of_nhds
    have hy : D (axis 1) a o = 0 :=
      ((germ_zero (anaD ha _)).mp ((dir_germ ha _).symm.trans hh.2)).self_of_nhds
    exact hn (by simp [E,hx,hy])
  · unfold X Y
    rw [dir_germ,dir_germ,dir_germ,germ_mul,germ_mul,germ_add,germ_eq]
    exact ((E_analytic ha).continuousAt.eventually_ne hn).mono fun x hx => (null_ratio a b x hx).1
  unfold X Y
  rw [dir_germ,dir_germ,dir_germ,germ_mul,germ_mul,germ_sub,germ_eq]
  exact ((E_analytic ha).continuousAt.eventually_ne hn).mono fun x hx => (null_ratio a b x hx).2

lemma germ_extra (hf : AnalyticAt ℝ f o) (he : ∀ᶠ x in 𝓝 o, wirtinger f x = 0) :
    Additional (germ (re_ana hf)) (germ (im_ana hf)) := by
  unfold Additional X Y
  simp only [dir_germ,germ_add,germ_sub,germ_zero]
  constructor
  · filter_upwards [hf.eventually_analyticAt,he] with x hx he
    change D (axis 0) (fun u => reCLM (f u)) x + D (axis 1) (fun u => imCLM (f u)) x = 0
    rw [D_component hx,D_component hx]
    simpa [wirtinger] using congrArg Complex.re he
  filter_upwards [hf.eventually_analyticAt,he] with x hx he
  change D (axis 0) (fun u => imCLM (f u)) x - D (axis 1) (fun u => reCLM (f u)) x = 0
  rw [D_component hx,D_component hx]
  simpa [wirtinger] using congrArg Complex.im he

lemma germ_polynomial (hm : AnalyticAt ℝ m o) (hn : AnalyticAt ℝ n o)
    (he : ∀ᶠ x in 𝓝 o, E m x*E₂ n x - E n x*E₂ m x = 0) :
    NullRoot (germ hm) (germ hn) := by
  unfold NullRoot E₂re E₂im X Y
  simp only [dir_germ,germ_add,germ_sub,germ_mul,germ_eq]
  constructor
  · filter_upwards [he] with x hx
    simpa [E,E₂] using congrArg Complex.re (sub_eq_zero.mp hx)
  filter_upwards [he] with x hx
  simpa [E,E₂] using congrArg Complex.im (sub_eq_zero.mp hx)

end Heat.Helmholtz.Null
