module

public import Heat.Helmholtz.ShapeCR

@[expose] public section

/-! Spatial chain rule for a holomorphic function of one complex analytic coordinate. -/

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

lemma Chart.real_rows (h : Chart u x y) (hj : AnalyticAt ℂ j (coords (pair x y p))) :
    table h.sub (Flows.Hol.real_analytic hj) 1 0 = (h.lift hj.deriv).re ∧
    table h.sub (Flows.Hol.real_analytic hj) 0 1 = -(h.lift hj.deriv).im := by
  simp only [table,binary,Function.iterate_succ_apply',Function.iterate_zero_apply,
    Bivariate.X,Bivariate.Y,Bivariate.value,pull_at]
  have hr := (Flows.Hol.real_analytic hj.deriv).comp h.sub.pair_ana
  have hi := (Flows.Hol.imag_analytic hj.deriv).comp h.sub.pair_ana
  have he := h.sub.pair_cont.eventually (coords.continuousAt.eventually hj.eventually_analyticAt)
  constructor
  · apply (Null.eq_iff _ hr).mpr
    filter_upwards [he] with x hx
    rw [Function.comp_apply,Flows.Hol.real_step hx.differentiableAt,Flows.Hol.x_one,mul_one]
    rfl
  apply (Null.eq_iff _ hi.neg).mpr
  filter_upwards [he] with x hx
  rw [Function.comp_apply,Flows.Hol.real_step hx.differentiableAt,Flows.Hol.y_imag]
  simp [Flows.Hol.imagPart]

lemma Chart.imag_rows (h : Chart u x y) (hj : AnalyticAt ℂ j (coords (pair x y p))) :
    table h.sub (Flows.Hol.imag_analytic hj) 1 0 = (h.lift hj.deriv).im ∧
    table h.sub (Flows.Hol.imag_analytic hj) 0 1 = (h.lift hj.deriv).re := by
  simp only [table,binary,Function.iterate_succ_apply',Function.iterate_zero_apply,
    Bivariate.X,Bivariate.Y,Bivariate.value,pull_at]
  have hr := (Flows.Hol.real_analytic hj.deriv).comp h.sub.pair_ana
  have hi := (Flows.Hol.imag_analytic hj.deriv).comp h.sub.pair_ana
  have he := h.sub.pair_cont.eventually (coords.continuousAt.eventually hj.eventually_analyticAt)
  constructor
  · apply (Null.eq_iff _ hi).mpr
    filter_upwards [he] with x hx
    rw [Function.comp_apply,Flows.Hol.imag_step hx.differentiableAt,Flows.Hol.x_one,mul_one]
    rfl
  apply (Null.eq_iff _ hr).mpr
  filter_upwards [he] with x hx
  rw [Function.comp_apply,Flows.Hol.imag_step hx.differentiableAt,Flows.Hol.y_imag]
  simp [Flows.Hol.realPart]

lemma Chart.chain (h : Chart u x y) (hj : AnalyticAt ℂ j (coords (pair x y p))) :
    G (h.lift hj) = h.lift hj.deriv • G u := by
  have hr := Singular.track_grad (h.tracks (Flows.Hol.real_analytic hj)) 0 0
  have hi := Singular.track_grad (h.tracks (Flows.Hol.imag_analytic hj)) 0 0
  simp only [Nat.reduceAdd] at hr hi
  rw [table_at,(h.real_rows hj).1,(h.real_rows hj).2] at hr
  rw [table_at,(h.imag_rows hj).1,(h.imag_rows hj).2] at hi
  exact complex_components.mpr ⟨hr,hi⟩

end Heat.Helmholtz.Elliptic
