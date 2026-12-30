module

public import Heat.Helmholtz.ShapeStereographic

@[expose] public section

/-! Pullback by a complex submersion is an injective homomorphism on holomorphic germs. -/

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

variable {ι : Q p} {F₀ F₁ F₂ : ℂ → ℂ}

lemma Chart.lift_eq (h : Chart z x y) (h₁ : AnalyticAt ℂ F₁ (coords (pair x y p)))
    (h₂ : AnalyticAt ℂ F₂ (coords (pair x y p))) :
    h.lift h₁ = h.lift h₂ ↔ F₁ =ᶠ[𝓝 (coords (pair x y p))] F₂ := by
  have hr := Null.eq_iff ((Flows.Hol.real_analytic h₁).comp h.sub.pair_ana)
    ((Flows.Hol.real_analytic h₂).comp h.sub.pair_ana)
  have hi := Null.eq_iff ((Flows.Hol.imag_analytic h₁).comp h.sub.pair_ana)
    ((Flows.Hol.imag_analytic h₂).comp h.sub.pair_ana)
  constructor
  · intro he
    have hc : ∀ᶠ y in 𝓝 (pair x y p), F₁ (coords y) = F₂ (coords y) := by
      apply h.sub.recover
      filter_upwards [hr.mp (congrArg QuadraticAlgebra.re he),
        hi.mp (congrArg QuadraticAlgebra.im he)] with w hw hw' using Complex.ext hw hw'
    have hd : Tendsto coords.symm (𝓝 (coords (pair x y p))) (𝓝 (pair x y p)) := by
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using
        (coords.symm.continuousAt (x := coords (pair x y p))).tendsto
    filter_upwards [hd.eventually hc] with w hw
    rwa [coords.apply_symm_apply] at hw
  intro he
  have hs := h.sub.pair_cont.eventually (coords.continuousAt.eventually he)
  exact eq (hr.mpr (hs.mono fun _ hh => congrArg Complex.re hh))
    (hi.mpr (hs.mono fun _ hh => congrArg Complex.im hh))

lemma Chart.lift_const (h : Chart z x y) (a : ℂ) :
    h.lift (d := fun _ => a) analyticAt_const = number p a := rfl

lemma Chart.lift_id (h : Chart z x y) : h.lift (d := id) analyticAt_id = z := by
  apply eq
  · rw [←h.left]
    apply (Null.eq_iff ((Flows.Hol.real_analytic (j:=id) analyticAt_id).comp h.sub.pair_ana) _).mpr
    exact Eventually.of_forall fun _ => Flows.Hol.coord_re _
  rw [←h.right]
  apply (Null.eq_iff ((Flows.Hol.imag_analytic (j:=id) analyticAt_id).comp h.sub.pair_ana) _).mpr
  exact Eventually.of_forall fun _ => Flows.Hol.coord_im _

lemma Chart.lift_add (h : Chart z x y) (h₁ : AnalyticAt ℂ F₁ (coords (pair x y p)))
    (h₂ : AnalyticAt ℂ F₂ (coords (pair x y p))) :
    h.lift (h₁.add h₂) = h.lift h₁ + h.lift h₂ := rfl

lemma Chart.lift_sub (h : Chart z x y) (h₁ : AnalyticAt ℂ F₁ (coords (pair x y p)))
    (h₂ : AnalyticAt ℂ F₂ (coords (pair x y p))) :
    h.lift (h₁.sub h₂) = h.lift h₁ - h.lift h₂ := rfl

lemma Chart.lift_mul (h : Chart z x y) (h₁ : AnalyticAt ℂ F₁ (coords (pair x y p)))
    (h₂ : AnalyticAt ℂ F₂ (coords (pair x y p))) :
    h.lift (h₁.mul h₂) = h.lift h₁ * h.lift h₂ := by
  have hr₁ := (Flows.Hol.real_analytic h₁).comp h.sub.pair_ana
  have hr₂ := (Flows.Hol.real_analytic h₂).comp h.sub.pair_ana
  have hi₁ := (Flows.Hol.imag_analytic h₁).comp h.sub.pair_ana
  have hi₂ := (Flows.Hol.imag_analytic h₂).comp h.sub.pair_ana
  apply eq
  · rw [real_mul]
    apply (Null.eq_iff ((Flows.Hol.real_analytic (h₁.mul h₂)).comp h.sub.pair_ana)
      ((hr₁.mul hr₂).sub (hi₁.mul hi₂))).mpr
    exact Eventually.of_forall fun _ => Complex.mul_re _ _
  rw [imag_mul]
  apply (Null.eq_iff ((Flows.Hol.imag_analytic (h₁.mul h₂)).comp h.sub.pair_ana)
    ((hr₁.mul hi₂).add (hi₁.mul hr₂))).mpr
  exact Eventually.of_forall fun _ => Complex.mul_im _ _

end Heat.Helmholtz.Elliptic
