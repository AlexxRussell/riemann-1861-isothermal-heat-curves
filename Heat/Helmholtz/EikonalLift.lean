module

public import Heat.Helmholtz.EikonalReduction
public import Heat.Flows.HolHarmonic
public import Mathlib.Analysis.Complex.HasPrimitives

@[expose] public section

/-! Every harmonic analytic label germ is the real part of a holomorphic germ. -/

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

lemma real_fderiv (h : DifferentiableAt ℂ j (coords q))
    (hd : deriv j (coords q) = gradC R (coords q)) :
    fderiv ℝ (Flows.Hol.realPart j) q = fderiv ℝ R q := by
  have he (v : Labels) : fderiv ℝ (Flows.Hol.realPart j) q v = (gradC R (coords q) * coords v).re := by
    rw [← hd]
    exact Flows.Hol.real_step h _
  ext v
  rw [labels_decomp v,map_add,map_add,map_smul,map_smul,map_smul,map_smul,he,he,
    Flows.Hol.grad_eval]
  simp [step]

lemma holomorphic_lift (h : AnalyticAt ℝ R q)
    (hh : ∀ᶠ y in 𝓝 q, harmonicAt R y) :
    ∃ J, AnalyticAt ℂ J (coords q) ∧ Flows.Hol.realPart J =ᶠ[𝓝 q] R := by
  obtain ⟨U,hU,ho,hq⟩ := mem_nhds_iff.mp (h.eventually_analyticAt.and hh)
  have ha := Flows.Hol.grad_analytic ho (fun _ hy => (hU hy).1)
    (fun _ hy => (hU hy).2) hq
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp ha.eventually_analyticAt
  have hd : DifferentiableOn ℂ (gradC R) (Metric.ball (coords q) r) :=
    fun _ hy => (hb hy).differentiableAt.differentiableWithinAt
  obtain ⟨J,hj,he⟩ := hd.isExactOn_ball.with_val_at (coords q) (R q : ℂ)
  have hJ : AnalyticAt ℂ J (coords q) := by
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    filter_upwards [Metric.ball_mem_nhds (coords q) hr] with w hw using (he _ hw).differentiableAt
  have hf : ∀ᶠ y in 𝓝 q, DifferentiableAt ℝ (Flows.Hol.realPart J - R) y ∧
      fderiv ℝ (Flows.Hol.realPart J - R) y = 0 := by
    filter_upwards [h.eventually_analyticAt,(Flows.Hol.real_analytic hJ).eventually_analyticAt,
      coords.continuousAt.eventually (Metric.ball_mem_nhds (coords q) hr)] with y hy hY hw
    have hx := he _ hw
    refine ⟨hY.differentiableAt.sub hy.differentiableAt,?_⟩
    rw [fderiv_sub hY.differentiableAt hy.differentiableAt,
      real_fderiv hx.differentiableAt hx.deriv,sub_self]
  obtain ⟨s,hs,hc⟩ := Metric.mem_nhds_iff.mp hf
  obtain ⟨c,hl⟩ := Metric.isOpen_ball.exists_is_const_of_fderiv_eq_zero
    (convex_ball q s).isPreconnected (f := Flows.Hol.realPart J - R)
    (fun _ hy => (hc hy).1.differentiableWithinAt) (fun _ hy => (hc hy).2)
  have hz := hl q (Metric.mem_ball_self hs)
  simp [Flows.Hol.realPart,hj] at hz
  refine ⟨J,hJ,?_⟩
  filter_upwards [Metric.ball_mem_nhds q hs] with y hy
  exact sub_eq_zero.mp ((hl y hy).trans hz.symm)

lemma imaginary_constant (h : AnalyticAt ℂ j w₀)
    (he : ∀ᶠ w in 𝓝 w₀, (j w).re = 0) :
    ∃ d : ℝ, ∀ᶠ w in 𝓝 w₀, j w = d * Complex.I := by
  have hd : ∀ᶠ w in 𝓝 w₀, DifferentiableAt ℂ j w ∧ deriv j w = 0 := by
    filter_upwards [h.eventually_analyticAt,he.eventually_nhds] with w hw hq
    obtain ⟨y,rfl⟩ := coords.surjective w
    have hg : Flows.Hol.realPart j =ᶠ[𝓝 y] fun _ => 0 := coords.continuousAt.eventually hq
    refine ⟨hw.differentiableAt,?_⟩
    rw [← Flows.Hol.grad_hol hw.differentiableAt,Flows.Hol.grad_eval]
    simp [step,hg.fderiv_eq]
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp hd
  refine ⟨(j w₀).im,?_⟩
  filter_upwards [Metric.ball_mem_nhds w₀ hr] with w hw
  have hc := Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball w₀ r).isPreconnected
    (f := j) (fun _ hx => (hb hx).1.differentiableWithinAt) (fun _ hx => (hb hx).2)
    hw (Metric.mem_ball_self hr)
  rw [hc]
  apply Complex.ext <;> simp [he.self_of_nhds]

lemma second_real_step (h : AnalyticAt ℂ j (coords q)) :
    step e₁ (step e₁ (Flows.Hol.realPart j)) q = (deriv (deriv j) (coords q)).re := by
  have hh : step e₁ (Flows.Hol.realPart j) =ᶠ[𝓝 q] Flows.Hol.realPart (deriv j) := by
    filter_upwards [coords.continuousAt.eventually h.eventually_analyticAt] with y hy
    rw [Flows.Hol.real_step hy.differentiableAt,Flows.Hol.x_one,mul_one]
    rfl
  rw [step,hh.fderiv_eq,← step,Flows.Hol.real_step h.deriv.differentiableAt,
    Flows.Hol.x_one,mul_one]

end Heat.Helmholtz.Elliptic
