module

public import Heat.Helmholtz.ShapeComponents

@[expose] public section

/-! A complex scalar with differential proportional to the differential of a null coordinate factors holomorphically. -/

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

variable {S : Labels → ℝ}

lemma Chart.cr (h : Chart u x y) (ha : AnalyticAt ℝ R (pair x y p))
    (hb : AnalyticAt ℝ S (pair x y p))
    (hx : table h.sub hb 1 0 = -table h.sub ha 0 1)
    (hy : table h.sub hb 0 1 = table h.sub ha 1 0) :
    ∀ᶠ z in 𝓝 (pair x y p), Flows.Hol.CR R S z := by
  apply h.sub.recover
  simp only [table,binary,Function.iterate_succ_apply',Function.iterate_zero_apply,
    Bivariate.X,Bivariate.Y,Bivariate.value,pull_at] at hx hy
  have h₁ := (Null.eq_iff ((Bivariate.step_analytic hb e₁).comp h.sub.pair_ana)
    ((Bivariate.step_analytic ha e₂).comp h.sub.pair_ana).neg).mp hx
  have h₂ := (Null.eq_iff _ _).mp hy
  exact h₁.and h₂

lemma analytic_join (ha : AnalyticAt ℝ R q) (hb : AnalyticAt ℝ S q)
    (he : ∀ᶠ z in 𝓝 q, Flows.Hol.CR R S z) :
    AnalyticAt ℂ (Flows.Hol.join R S) (coords q) := by
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  have hc : Tendsto coords.symm (𝓝 (coords q)) (𝓝 q) := by
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using
      (coords.symm.continuousAt (x := coords q)).tendsto
  filter_upwards [hc.eventually (he.and (ha.eventually_analyticAt.and hb.eventually_analyticAt))]
    with w hw
  obtain ⟨y,rfl⟩ := coords.surjective w
  rw [coords.symm_apply_apply] at hw
  exact (Flows.Hol.holomorphic hw.2.1.differentiableAt hw.2.2.differentiableAt hw.1).differentiableAt

lemma Chart.holomorphic (h : Chart u x y) (hu : ComplexCoordinate u)
    (he : G f = g • G u) :
    ∃ j : ℂ → ℂ, ∃ hj : AnalyticAt ℂ j (coords (pair x y p)), h.lift hj = f := by
  obtain ⟨h₁,h₂⟩ := basic_components he
  obtain ⟨R,ha,hr⟩ := h.descend h₁
  obtain ⟨S,hb,hi⟩ := h.descend h₂
  obtain ⟨h₃,h₄⟩ := complex_components.mp he
  have hr' := Singular.track_grad (h.tracks ha) 0 0
  have hi' := Singular.track_grad (h.tracks hb) 0 0
  rw [hr,h₃] at hr'
  rw [hi,h₄] at hi'
  obtain ⟨h₅,h₆⟩ := hu.unique hr'.symm
  obtain ⟨h₇,h₈⟩ := hu.unique hi'.symm
  have hJ := analytic_join ha hb (h.cr ha hb (by rw [h₇,h₆,neg_neg]) (h₈.trans h₅.symm))
  refine ⟨_,hJ,?_⟩
  rw [table_at] at hr hi
  apply eq
  · rw [←hr]
    apply (Null.eq_iff ((Flows.Hol.real_analytic hJ).comp h.sub.pair_ana) _).mpr
    exact Eventually.of_forall fun _ => congrFun (Flows.Hol.real_join R S) _
  rw [←hi]
  apply (Null.eq_iff ((Flows.Hol.imag_analytic hJ).comp h.sub.pair_ana) _).mpr
  exact Eventually.of_forall fun _ => congrFun (Flows.Hol.imag_join R S) _

end Heat.Helmholtz.Elliptic
