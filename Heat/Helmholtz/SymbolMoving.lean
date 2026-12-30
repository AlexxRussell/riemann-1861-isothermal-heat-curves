module

public import Heat.Helmholtz.SymbolMenu

@[expose] public section

/-! Moving rank-one Hessians give a cubic power for the null-line determinant. -/

noncomputable section
namespace Heat.Helmholtz.Symbol
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Bivariate (step step_analytic step_second)


variable {x : Point} {a b c f g R : Scalar} {F : Labels → ℝ} {v w y : Labels}

lemma moving_determinant (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x)
    (hr : AnalyticAt ℝ R x)
    (he : ∀ u, D u g =ᶠ[𝓝 x] fun z => R z * D u f z) (u t : Point) :
    determinant u t f g x = line u t R x * line u t f x ^ 2 := by
  have h₂ (v w : Point) : D v (D w g) x =
      D v R x*D w f x + R x*D v (D w f) x := by
    rw [D_congr v (he w),D_mul v hr (anaD hf w)]
  have h₁ (v : Point) := (he v).eq_of_nhds
  have hm : D t R x * D u f x = D u R x * D t f x := by
    have hv := D_comm t u hg
    rw [h₂,h₂,D_comm t u hf] at hv
    exact add_right_cancel hv
  unfold determinant line square
  simp only [h₂,h₁]
  apply Complex.ext <;> simp [sq]
  · linear_combination -D t f x*hm
  linear_combination D u f x*hm

def direction (F : Labels → ℝ) (v w y : Labels) :=
  step v (step w F) y / step v (step v F) y

def Ordered (v w : Labels) : Prop := (v = e₁ ∧ w = e₂) ∨ (v = e₂ ∧ w = e₁)

structure Moving (F : Labels → ℝ) (v w y : Labels) : Prop where
  order : Ordered v w
  singular : ∀ᶠ z in 𝓝 y, Null.detH F z = 0
  nonzero : step v (step v F) y ≠ 0
  varies : fderiv ℝ (direction F v w) y ≠ 0

lemma Moving.analytic (h : Moving F v w y) (hf : AnalyticAt ℝ F y) :
    AnalyticAt ℝ (direction F v w) y :=
  (step_analytic (step_analytic hf w) v).div (step_analytic (step_analytic hf v) v) h.nonzero

lemma Moving.first_ne (h : Moving F v w y) :
    fderiv ℝ (step v F) y ≠ 0 := by
  intro he
  exact h.nonzero (by rw [step,he]; rfl)

lemma Moving.depends (h : Moving F v w y) (hf : AnalyticAt ℝ F y) :
    ∀ᶠ z in 𝓝 y, step e₁ (step w F) z = direction F v w z * step e₁ (step v F) z ∧
      step e₂ (step w F) z = direction F v w z * step e₂ (step v F) z := by
  filter_upwards [h.singular,hf.eventually_analyticAt,
    (step_analytic (step_analytic hf v) v).continuousAt.eventually_ne h.nonzero] with z hz ha hn
  have hm : step e₂ (step e₁ F) z = step e₁ (step e₂ F) z := by
    rw [step_second _ _ ha,step_second _ _ ha]
    exact (ha.contDiffAt (n := 2) |>.isSymmSndFDerivAt (by simp)).eq e₂ e₁
  rw [Null.detH,← step_second _ _ ha,← step_second _ _ ha,← step_second _ _ ha] at hz
  have hv : step v (step w F) z = direction F v w z * step v (step v F) z :=
    (div_mul_cancel₀ _ hn).symm
  have hw : step w (step w F) z = direction F v w z * step w (step v F) z := by
    rw [direction]
    field_simp
    rcases h.order with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rw [hm] <;> linear_combination hz
  rcases h.order with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨hv,hw⟩
  exact ⟨hw,hv⟩

lemma Moving.factor (h : Moving F v w (pair a b x))
    (ha : AnalyticAt ℝ a x) (hb : AnalyticAt ℝ b x) (hf : AnalyticAt ℝ F (pair a b x))
    (u t : Point) :
    determinant u t (step v F ∘ pair a b) (step w F ∘ pair a b) x =
      line u t (direction F v w ∘ pair a b) x * line u t (step v F ∘ pair a b) x ^ 2 := by
  apply moving_determinant ((step_analytic hf v).comp (Null.ana_pair ha hb))
    ((step_analytic hf w).comp (Null.ana_pair ha hb)) ((h.analytic hf).comp (Null.ana_pair ha hb))
  intro l
  filter_upwards [ha.eventually_analyticAt,hb.eventually_analyticAt,
    (Null.ana_pair ha hb).continuousAt.eventually (h.depends hf),
    (Null.ana_pair ha hb).continuousAt.eventually hf.eventually_analyticAt] with z ha hb hd hf
  rw [d_pair ha hb (step_analytic hf w),d_pair ha hb (step_analytic hf v),hd.1,hd.2,Function.comp_apply]
  ring

end Heat.Helmholtz.Symbol
