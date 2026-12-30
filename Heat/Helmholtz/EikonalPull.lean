module

public import Heat.Helmholtz.EikonalDrift

@[expose] public section

/-! The real profile equation is the real part of a holomorphic scalar ordinary differential equation. -/

noncomputable section
namespace Heat.Helmholtz.Elliptic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff ComplexConjugate

open Null (germs diff)
open Line (evaluate)

variable {p : Point} {f g h k l m u v w z : Q p} {A B C D E F N T L : V p}
  {i j : Fin 3} {a b : germs p}

open Recovery (Model Law System Rows)
open Singular (Vec3 Mat3)
open Roots (vec mat)

variable {M : Law} {X Y : Model p} {U W : Umbilic.Vec p}

variable {Y₀ : V p}

open Singular (direction Components)
open Umbilic (walk speed)

open Flows.Hol (coords harmonicAt gradC)
open Bivariate (step)

variable {q : Labels} {j : ℂ → ℂ} {w₀ : ℂ} {R : Labels → ℝ} {σ : ℝ}

open Recovery (pull pull_at table table_at table_tracks binary)

variable {x y : Scalar} {d : ℂ → ℂ}

def ODE (σ : ℝ) (d j : ℂ → ℂ) (z : ℂ) :=
  deriv (deriv j) z + d z * deriv j z - σ * j z

lemma ode_analytic (hd : AnalyticAt ℂ d w₀) (hj : AnalyticAt ℂ j w₀) :
    AnalyticAt ℂ (ODE σ d j) w₀ :=
  (hj.deriv.deriv.add (hd.mul hj.deriv)).sub (analyticAt_const.mul hj)

def RealEquation (σ : ℝ) (d : ℂ → ℂ) (R : Labels → ℝ) (z : Labels) :=
  step e₁ (step e₁ R) z + step e₁ R z * (d (coords z)).re +
    step e₂ R z * (d (coords z)).im = σ * R z

lemma real_equation (σ : ℝ) (d : ℂ → ℂ) (hj : AnalyticAt ℂ j (coords q)) :
    RealEquation σ d (Flows.Hol.realPart j) q ↔ (ODE σ d j (coords q)).re = 0 := by
  rw [RealEquation,second_real_step hj,Flows.Hol.real_step hj.differentiableAt,
    Flows.Hol.real_step hj.differentiableAt,ODE,Flows.Hol.realPart]
  simp only [Flows.Hol.x_one,Flows.Hol.y_imag,mul_one,Complex.sub_re,Complex.add_re,
    Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im]
  constructor <;> intro h <;> linarith

lemma Chart.remainder (h : Chart u x y) (hd : Drift u d) (ha : AnalyticAt ℝ R (pair x y p)) :
    remainderMode u (table h.sub ha) = Null.const p σ * table h.sub ha 0 0 ↔
      ∀ᶠ z in 𝓝 (pair x y p), RealEquation σ d R z := by
  have hx := Bivariate.step_analytic ha e₁
  have hy := Bivariate.step_analytic ha e₂
  have hxx := Bivariate.step_analytic hx e₁
  have hr := (Flows.Hol.real_analytic (h.analytic hd)).comp h.sub.pair_ana
  have hi := (Flows.Hol.imag_analytic (h.analytic hd)).comp h.sub.pair_ana
  have hs : AnalyticAt ℝ (fun _ : Point => σ) p := analyticAt_const
  have hb := h.sub.pair_ana
  rw [remainderMode,← (delta_components u).1,← (delta_components u).2,h.drift hd]
  simp only [table,binary,Function.iterate_succ_apply',Function.iterate_zero_apply,
    Bivariate.X,Bivariate.Y,Bivariate.value,pull_at]
  change Null.atPoint (((hxx.comp hb).add ((hx.comp hb).mul hr)).add ((hy.comp hb).mul hi)) =
    Null.atPoint (hs.mul (ha.comp hb)) ↔ _
  rw [Null.eq_iff]
  exact ⟨fun he => h.sub.recover he,fun he => h.sub.pair_cont.eventually he⟩

lemma real_germ (σ : ℝ) (d : ℂ → ℂ) (hj : AnalyticAt ℂ j (coords q)) :
    (∀ᶠ z in 𝓝 q, RealEquation σ d (Flows.Hol.realPart j) z) ↔
    ∀ᶠ w in 𝓝 (coords q), (ODE σ d j w).re = 0 := by
  constructor
  · intro h
    have hc : Tendsto coords.symm (𝓝 (coords q)) (𝓝 q) := by
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using
        (coords.symm.continuousAt (x := coords q)).tendsto
    filter_upwards [hj.eventually_analyticAt,hc.eventually h] with w hw hy
    obtain ⟨z,rfl⟩ := coords.surjective w
    rw [coords.symm_apply_apply] at hy
    exact (real_equation σ d hw).mp hy
  intro h
  filter_upwards [coords.continuousAt.eventually (hj.eventually_analyticAt.and h)] with z hz
  exact (real_equation σ d hz.1).mpr hz.2

end Heat.Helmholtz.Elliptic
