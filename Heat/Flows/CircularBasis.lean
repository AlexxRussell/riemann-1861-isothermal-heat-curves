module

public import Heat.Flows.CircularModes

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

namespace Circular
open Surface
variable {k l : ℝ} {C D : Labels → ℝ} {c d : ℝ → ℝ} {y : Point}

variable {θ : Scalar} {μ ν η ε : ℝ}
local notation "z₀" => Heat.Weighted.Z

variable {v : germs p}

def ev (p : Labels) (μ : ℝ) (i : Fin 2) :=
  Bivariate.atPoint (p := p) (analytic_scalar i (even_analytic μ _))
def od (p : Labels) (μ : ℝ) (i : Fin 2) :=
  Bivariate.atPoint (p := p) (analytic_scalar i (odd_analytic μ _))

lemma wronskian (p : Labels) (μ : ℝ) (i : Fin 2) :
    ev p μ i * ev p μ i - scalar p μ * od p μ i * od p μ i = 1 := by
  have he := analytic_scalar (z := p) i (even_analytic μ _)
  have ho := analytic_scalar (z := p) i (odd_analytic μ _)
  apply (Bivariate.eq_iff ((he.mul he).sub (((analyticAt_const (v := μ)).mul ho).mul ho))
    (analyticAt_const (v := (1:ℝ)))).mpr
  exact Eventually.of_forall fun z => determinant μ (z i)

lemma diff_ev (p v : Labels) (μ : ℝ) (i : Fin 2) :
    diff v (ev p μ i) = scalar p μ * od p μ i * scalar p (v i) := by
  have hh := analytic_scalar (z := p) i (odd_analytic μ _)
  apply (Bivariate.eq_iff (step_analytic (analytic_scalar (z := p) i (even_analytic μ _)) v)
    (((analyticAt_const (v := μ)).mul hh).mul (analyticAt_const (v := v i)))).mpr
  filter_upwards with z
  rw [step_pure v i (even_analytic μ _),even_deriv]
  rfl

lemma diff_od (p v : Labels) (μ : ℝ) (i : Fin 2) :
    diff v (od p μ i) = ev p μ i * scalar p (v i) := by
  have hh := analytic_scalar (z := p) i (even_analytic μ _)
  apply (Bivariate.eq_iff (step_analytic (analytic_scalar (z := p) i (odd_analytic μ _)) v)
    (hh.mul (analyticAt_const (v := v i)))).mpr
  filter_upwards with z
  rw [step_pure v i (odd_analytic μ _),odd_deriv]
  rfl

@[simp] lemma X_ev0 (p : Labels) (μ : ℝ) :
    diff e₁ (ev p μ 0) = scalar p μ * od p μ 0 := by
  rw [diff_ev,show scalar p (e₁ 0) = 1 from rfl,mul_one]

@[simp] lemma X_ev1 (p : Labels) (μ : ℝ) :
    diff e₁ (ev p μ 1) = 0 := by
  rw [diff_ev,show scalar p (e₁ 1) = 0 from rfl,mul_zero]

@[simp] lemma X_od0 (p : Labels) (μ : ℝ) :
    diff e₁ (od p μ 0) = ev p μ 0 := by
  rw [diff_od,show scalar p (e₁ 0) = 1 from rfl,mul_one]

@[simp] lemma X_od1 (p : Labels) (μ : ℝ) :
    diff e₁ (od p μ 1) = 0 := by
  rw [diff_od,show scalar p (e₁ 1) = 0 from rfl,mul_zero]

@[simp] lemma Y_ev0 (p : Labels) (μ : ℝ) :
    diff e₂ (ev p μ 0) = 0 := by
  rw [diff_ev,show scalar p (e₂ 0) = 0 from rfl,mul_zero]

@[simp] lemma Y_ev1 (p : Labels) (μ : ℝ) :
    diff e₂ (ev p μ 1) = scalar p μ * od p μ 1 := by
  rw [diff_ev,show scalar p (e₂ 1) = 1 from rfl,mul_one]

@[simp] lemma Y_od0 (p : Labels) (μ : ℝ) :
    diff e₂ (od p μ 0) = 0 := by
  rw [diff_od,show scalar p (e₂ 0) = 0 from rfl,mul_zero]

@[simp] lemma Y_od1 (p : Labels) (μ : ℝ) :
    diff e₂ (od p μ 1) = ev p μ 1 := by
  rw [diff_od,show scalar p (e₂ 1) = 1 from rfl,mul_one]

end Circular
end Transnormal
end Heat.Flows
