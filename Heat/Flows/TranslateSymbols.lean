module

public import Heat.Flows.TranslateModel

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Transnormal
open Quadratic Thermal Bivariate Split FiniteHeat Heat.Helmholtz
open scoped ContDiff

variable {B U : Set Point} {a b f : Scalar} {x : Point} {I J : Set ℝ} {u : ℝ → Scalar}
    {E : Point → Point → Prop} {A : Labels → Point} {W : Labels → Labels}
    {p : Labels} {F : Labels → ℝ} {t s : ℝ} {L M : ℝ → ℝ → ℝ}


namespace Translation
variable {l m n z : ℝ → ℝ} {k d μ α β γ δ : ℝ} {v w : Coeff 4}

def thirdMetric (d k : ℝ) (p : Labels) : Point :=
  ![1+d^2*exp (2*p 1),k*p 1*d^2*exp (2*p 1),0]

def shape (k s : ℝ) := exp (-2*k*s)

lemma shape_diff (k s : ℝ) : deriv (shape k) s = -2*k*shape k s := by
  refine (((hasDerivAt_id' s).const_mul (-2*k)).exp).deriv.trans ?_
  unfold shape
  ring

lemma shape_second (k s : ℝ) : deriv (deriv (shape k)) s = -2*k*deriv (shape k) s := by
  have h : DifferentiableAt ℝ (shape k) s := by unfold shape; fun_prop
  conv_lhs => rw [funext (shape_diff k)]
  exact (h.hasDerivAt.const_mul (-2*k)).deriv

lemma third_eval (d k s y L₁ L₂ M M₁ M₂ : ℝ) :
    reduceAt (thirdMetric d k) 0 s y L₁ L₂ M M₁ M₂ =
      L₂+y*M₂ + exp (2*y)*(d^2*L₂ + y*(d^2*(M₂+2*k*M₁))) := by
  simp only [reduceAt,thirdMetric,cons_val,Pi.zero_apply]
  ring

def third (d k : ℝ) (hd : d ≠ 0) (hk : k ≠ 0) : Model where
  metric := thirdMetric d k
  drift := 0
  shape := shape k
  slope := -2*k
  rate := 0
  tailRate := 4*k^2
  compatible := Or.inl rfl
  analytic := by
    intro s
    apply ContDiffAt.analyticAt
    unfold shape
    fun_prop
  regular := by
    intro s
    rw [shape_diff]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hk) (exp_ne_zero _)
  equation := shape_second k
  force := by
    intro s t L₁ L₂ M M₁ M₂ α β he
    have hh : ∀ᶠ y in 𝓝 t, (α-L₂) + y*(β-M₂) =
        exp (2*y)*(d^2*L₂ + y*(d^2*(M₂+2*k*M₁))) := by
      filter_upwards [he] with y hy
      rw [third_eval] at hy
      linear_combination hy
    obtain ⟨_,_,ha,hb⟩ := independent (by norm_num : (2 : ℝ) ≠ 0) hh
    have h₁ := (mul_eq_zero.mp ha).resolve_left (pow_ne_zero _ hd)
    have h₂ := (mul_eq_zero.mp hb).resolve_left (pow_ne_zero _ hd)
    exact ⟨h₁,by linear_combination h₂⟩
  project := by
    intro s y v
    rw [third_eval,shape_second,shape_diff]
    simp only [form,generator,cons_val]
    ring

def fourthMetric (μ : ℝ) (p : Labels) : Point :=
  ![exp (-2*p 1) + μ*(p 0)^2,-μ*p 0,0]

def fourthDrift (μ : ℝ) (p : Labels) : Labels := ![μ*p 0,0]

lemma fourth_eval (μ s y L₁ L₂ M M₁ M₂ : ℝ) :
    reduceAt (fourthMetric μ) (fourthDrift μ) s y L₁ L₂ M M₁ M₂ =
      μ*(s^2*L₂-2*s*M₁+s*L₁) + y*(μ*(s^2*M₂+s*M₁)) +
        exp (-2*y)*(L₂+y*M₂) := by
  simp only [reduceAt,fourthMetric,fourthDrift,cons_val]
  ring

def fourth (μ : ℝ) : Model where
  metric := fourthMetric μ
  drift := fourthDrift μ
  shape := fun s => s
  slope := 0
  rate := μ
  tailRate := μ
  compatible := Or.inr rfl
  analytic := fun _ => analyticAt_id
  regular := by simp
  equation := by simp
  force := by
    intro s t L₁ L₂ M M₁ M₂ α β he
    have hh : ∀ᶠ y in 𝓝 t,
        (α-μ*(s^2*L₂-2*s*M₁+s*L₁)) + y*(β-μ*(s^2*M₂+s*M₁)) =
          exp (-2*y)*(L₂+y*M₂) := by
      filter_upwards [he] with y hy
      rw [fourth_eval] at hy
      linear_combination hy
    simpa only [zero_mul] using (independent (by norm_num : (-2:ℝ) ≠ 0) hh).2.2
  project := by
    intro s y v
    rw [fourth_eval]
    simp [form,generator]
    ring

end Translation
end Transnormal
end Heat.Flows
