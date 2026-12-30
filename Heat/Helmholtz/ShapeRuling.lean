module

public import Heat.Helmholtz.ShapeLift

@[expose] public section

/-! Pulling back the polynomial null chart through a complex submersion. -/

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

def rule (ι z : ℂ) : Vec3 ℂ := ![1-z*z,ι*(1+z*z),2*z]

lemma rule_analytic (c w : ℂ) (i : Fin 3) : AnalyticAt ℂ (fun z => rule c z i) w := by
  fin_cases i
  · exact analyticAt_const.sub (analyticAt_id.mul analyticAt_id)
  · exact analyticAt_const.mul (analyticAt_const.add (analyticAt_id.mul analyticAt_id))
  exact analyticAt_const.mul analyticAt_id

lemma Chart.lift_rule (h : Chart z x y) (hι : Orientation ι) (i : Fin 3) :
    h.lift (rule_analytic (ev p ι) (coords (pair x y p)) i) = ruling ι z i := by
  let H := coords (pair x y p)
  have hu : AnalyticAt ℂ id H := analyticAt_id
  have h₁ : AnalyticAt ℂ (fun _ => (1:ℂ)) H := analyticAt_const
  have h₂ : AnalyticAt ℂ (fun _ => (2:ℂ)) H := analyticAt_const
  have hi : AnalyticAt ℂ (fun _ => ev p ι) H := analyticAt_const
  fin_cases i
  · change h.lift (h₁.sub (hu.mul hu)) = 1-z^2
    rw [h.lift_sub h₁ (hu.mul hu),h.lift_mul hu hu,h.lift_id,h.lift_const,map_one,sq]
  · change h.lift (hi.mul (h₁.add (hu.mul hu))) = ι*(1+z^2)
    rw [h.lift_mul hi (h₁.add (hu.mul hu)),h.lift_add h₁ (hu.mul hu),h.lift_mul hu hu,h.lift_id,h.lift_const,h.lift_const,map_one,sq,
      ← constant hι.fixed]
  change h.lift (h₂.mul hu) = 2*z
  rw [h.lift_mul h₂ hu,h.lift_id,h.lift_const,map_ofNat]

lemma ComplexCoordinate.cancel (h : ComplexCoordinate z) (he : u • G z = v • G z) :
    u = v := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h.2
  exact (unit (f:=G z i) hi).mul_right_cancel (congrFun he i)

end Heat.Helmholtz.Elliptic
