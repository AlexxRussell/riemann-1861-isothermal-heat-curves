module

public import Heat.Helmholtz.EnvelopeDescent
public import Heat.Helmholtz.RankOneSystem

@[expose] public section

/-! The compatibility obstruction for the rank-one Hessian direction is
the inviscid Burgers equation.  The slope, intercept and both gradient
components are constant along its straight characteristics. -/

noncomputable section
namespace Heat.Helmholtz.Fiber
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

namespace Envelope

variable {p : Labels} {x : Point} {T F : Labels → ℝ}


open Bivariate

variable {f m : germs p}

structure Ruled (m f : germs p) : Prop where
  xy : X (Y f) = m * X (X f)
  yy : Y (Y f) = m * X (Y f)

def Line (m : germs p) := label p 0 + m * label p 1

def moment (f : germs p) :=
  f - (label p 0 * X f + label p 1 * Y f)

def Ruling (m : germs p) : Prop := Y m = m * X m

lemma Ruled.curl (h : Ruled m f) :
    (Y m - m * X m) * X (X f) = 0 := by
  have he := congrArg Y h.xy
  rw [yx,h.yy] at he
  have h₀ : X (m*X (Y f)) = X m*X (Y f) + m*X (X (Y f)) := diff_mul _ _ _
  have h₁ : Y (m*X (X f)) = Y m*X (X f) + m*Y (X (X f)) := diff_mul _ _ _
  have h₂ : Y (X (X f)) = X m*X (X f) + m*X (X (X f)) := by
    rw [yx,yx,h.xy]
    exact diff_mul _ _ _
  rw [h₀,h₁,h₂,h.xy] at he
  have h₃ : X (m*X (X f)) = X m*X (X f)+m*X (X (X f)) := diff_mul _ _ _
  rw [h₃] at he
  linear_combination -he

lemma Ruled.ruling (h : Ruled m f) (hn : X (X f) ≠ 0) : Ruling m := by
  apply sub_eq_zero.mp
  exact Singular.analytic_cancel hn ((mul_comm _ _).trans h.curl)

lemma Ruled.obstruction (h : Ruled m f) (hn : ¬ Ruling m) :
    ∃ a b d : ℝ, f = scalar p a * label p 0 + scalar p b * label p 1 + scalar p d := by
  have hh : X (X f) = 0 := not_not.mp (fun e => hn (h.ruling e))
  exact Bivariate.plane f hh (by rw [h.xy,hh,mul_zero]) (by rw [h.yy,h.xy,hh]; simp)

lemma Ruling.line (h : Ruling m) : Y (Line m) = m * X (Line m) := by
  unfold Ruling at h
  unfold Line
  simp only [diff_add,diff_mul,Y_left,Y_right,X_left,X_right]
  linear_combination label p 1 * h

lemma Ruled.first (h : Ruled m f) : Y (X f) = m * X (X f) := by
  rw [yx,h.xy]

lemma Ruled.moment_x (h : Ruled m f) : X (moment f) = -(Line m * X (X f)) := by
  unfold moment Line
  simp only [diff_add,diff_mul,diff_sub,X_left,X_right]
  linear_combination -label p 1 * h.xy

lemma Ruled.intercept (h : Ruled m f) : Y (moment f) = m * X (moment f) := by
  rw [h.moment_x]
  unfold moment Line
  simp only [diff_add,diff_mul,diff_sub,Y_left,Y_right]
  linear_combination -label p 0 * h.first - label p 1 * h.yy - (m * label p 1) * h.xy

lemma Ruled.parallel (h : Ruled m f) {c : ℝ} (hc : m = scalar p c) :
    ∃ d : ℝ, Y f - m * X f = scalar p d := by
  apply Bivariate.constant
  · have hh : X m = 0 := by rw [hc]; exact diff_scalar _ _
    simp only [diff_sub,diff_mul]
    linear_combination h.xy - X f * hh
  have hh : Y m = 0 := by rw [hc]; exact diff_scalar _ _
  simp only [diff_sub,diff_mul]
  linear_combination h.yy - X f * hh - m * yx f

def straight (c : ℝ) (q : Labels) := q 0 + c * q 1

lemma straight_parameter (p : Labels) (c : ℝ) : Parameter (straight c) p := by
  have ha : AnalyticAt ℝ (straight c) p := by
    unfold straight
    apply ContDiffAt.analyticAt
    fun_prop
  refine ⟨ha,?_⟩
  have h : X (Bivariate.atPoint ha) = 1 := by
    change X (label p 0 + scalar p c * label p 1) = 1
    simp
  have hh : ∀ᶠ q in 𝓝 p, step e₁ (straight c) q = 1 :=
    Germ.coe_eq.mp (congrArg Subtype.val h)
  exact hh.self_of_nhds ▸ one_ne_zero

theorem parallel (hf : AnalyticAt ℝ F p) {c : ℝ}
    (h : Ruled (scalar p c) (Bivariate.atPoint hf)) :
    ∃ (d : ℝ) (g : ℝ → ℝ), AnalyticAt ℝ g (straight c p) ∧
      ∀ᶠ q in 𝓝 p, F q = d*q 1 + g (straight c q) := by
  obtain ⟨d,hd⟩ := h.parallel (c:=c) rfl
  have he : AnalyticAt ℝ (fun q : Labels => F q - d*q 1) p :=
    hf.sub (analyticAt_const.mul ((ContinuousLinearMap.proj 1 :
      Labels →L[ℝ] ℝ).analyticAt p))
  have ht := straight_parameter p c
  have h₀ : Y (Bivariate.atPoint ht.ana) = scalar p c * X (Bivariate.atPoint ht.ana) := by
    change Y (Line (scalar p c)) = scalar p c * X (Line (scalar p c))
    simp [Line]
  have h₁ : Y (Bivariate.atPoint he) = scalar p c * X (Bivariate.atPoint he) := by
    let f := Bivariate.atPoint hf
    change Y (f - scalar p d * label p 1) = scalar p c * X (f - scalar p d * label p 1)
    simp only [diff_sub,diff_mul,diff_scalar,X_right,Y_right,f]
    linear_combination hd
  obtain ⟨g,hg,hg'⟩ := ht.constant_along h₀ he h₁
  refine ⟨d,g,hg,?_⟩
  filter_upwards [hg'] with q hq
  exact sub_eq_iff_eq_add'.mp hq

end Envelope

end Heat.Helmholtz.Fiber
