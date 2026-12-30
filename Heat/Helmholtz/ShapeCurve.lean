module

public import Heat.Helmholtz.ShapeRuling

@[expose] public section

/-! A moving complex center is a holomorphic null curve in the ruling parameter. -/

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

def Curve (ι z : Q p) (A : V p) :=
  ∃ x y, ∃ h : Chart z x y, ∃ (b : ℂ → ℂ) (c : Fin 3 → ℂ → ℂ),
    AnalyticAt ℂ b (coords (pair x y p)) ∧ ∀ i,
    ∃ hc : AnalyticAt ℂ (c i) (coords (pair x y p)), h.lift hc = A i ∧
      ∀ᶠ w in 𝓝 (coords (pair x y p)), deriv (c i) w = b w * rule (ev p ι) w i

def Parametric (ι z : Q p) (A : V p) :=
  ∃ t : Q p, ∀ i, G (A i) = (t*ruling ι z i) • G z

lemma Parametric.tangent (h : Parametric ι z A) :
    ∃ t : Q p, ∀ B, move B A = (t*along B z) • ruling ι z := by
  obtain ⟨t,ht⟩ := h
  refine ⟨t,fun B => ?_⟩
  funext i
  rw [move,along,ht,dotProduct_smul,Pi.smul_apply,smul_eq_mul,smul_eq_mul,along]
  ring

lemma Curve.parametric (h : Curve ι z A) (ho : Orientation ι) : Parametric ι z A := by
  obtain ⟨x,y,h,b,c,hb,he⟩ := h
  refine ⟨h.lift hb,fun i => ?_⟩
  obtain ⟨hc,hv,hw⟩ := he i
  have hh := (h.lift_eq hc.deriv (hb.mul (rule_analytic (ev p ι) _ i))).mpr hw
  rw [h.lift_mul hb (rule_analytic (ev p ι) _ i),h.lift_rule ho] at hh
  rw [←hv,h.chain,hh]

lemma Parametric.curve (h : Parametric ι z A) (ho : Orientation ι)
    (hz : ComplexCoordinate z) : Curve ι z A := by
  obtain ⟨t,ht⟩ := h
  obtain ⟨x,y,hx⟩ := hz.chart
  choose c hc he using fun i => hx.holomorphic hz (ht i)
  have hj (i : Fin 3) : hx.lift (hc i).deriv = t * ruling ι z i := by
    apply hz.cancel
    rw [← hx.chain (hc i),he,ht]
  let H := coords (pair x y p)
  have hi : AnalyticAt ℂ (fun _ => ev p ι) H := analyticAt_const
  have hh : AnalyticAt ℂ (fun _ => (2:ℂ)⁻¹) H := analyticAt_const
  have hb := hh.mul ((hc 0).deriv.sub (hi.mul (hc 1).deriv))
  have hv : hx.lift hb = t := by
    rw [hx.lift_mul hh ((hc 0).deriv.sub (hi.mul (hc 1).deriv)),
      hx.lift_sub (hc 0).deriv (hi.mul (hc 1).deriv),hx.lift_mul hi (hc 1).deriv,hj,hj,hx.lift_const,hx.lift_const,← constant ho.fixed]
    have hk : number p (2:ℂ)⁻¹ * 2 = 1 := by
      rw [←map_ofNat (number p) 2,← map_mul,inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0),map_one]
    linear_combination (number p (2:ℂ)⁻¹*t)*ho.normalized z + t*hk
  refine ⟨x,y,hx,_,c,hb,fun i => ⟨hc i,he i,?_⟩⟩
  apply (hx.lift_eq (hc i).deriv (hb.mul (rule_analytic (ev p ι) _ i))).mp
  rw [hx.lift_mul hb (rule_analytic (ev p ι) _ i),hx.lift_rule ho,hv,hj]

end Heat.Helmholtz.Elliptic
