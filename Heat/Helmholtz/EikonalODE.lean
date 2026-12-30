module

public import Heat.Helmholtz.EikonalPull

@[expose] public section

/-! The solution is unique up to an imaginary constant in the harmonic case. For a nonzero eigenvalue that constant fixes the forcing exactly. -/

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

structure Solution (σ : ℝ) (d j : ℂ → ℂ) (w₀ : ℂ) : Prop where
  analytic : AnalyticAt ℂ j w₀
  equation : ∃ η : ℝ, (σ ≠ 0 → η = 0) ∧ ∀ᶠ w in 𝓝 w₀, ODE σ d j w = η * Complex.I

lemma Solution.real (h : Solution σ d j w₀) :
    ∀ᶠ w in 𝓝 w₀, (ODE σ d j w).re = 0 := by
  obtain ⟨η,_,he⟩ := h.equation
  filter_upwards [he] with w hw
  simp [hw]

lemma ode_shift (σ r : ℝ) (d j : ℂ → ℂ) (w : ℂ) :
    ODE σ d (fun z => j z + r * Complex.I) w = ODE σ d j w - σ * (r * Complex.I) := by
  have hd : deriv (fun z => j z + r * Complex.I) = deriv j :=
    by simp only [deriv_add_const']
  simp only [ODE,hd]
  ring

theorem normalized_solution (hd : AnalyticAt ℂ d w₀) (hj : AnalyticAt ℂ j w₀)
    (he : ∀ᶠ w in 𝓝 w₀, (ODE σ d j w).re = 0) :
    ∃ J, Solution σ d J w₀ ∧ Flows.Hol.realPart J = Flows.Hol.realPart j := by
  obtain ⟨η,hη⟩ := imaginary_constant (ode_analytic hd hj) he
  by_cases hs : σ = 0
  · exact ⟨j,⟨hj,η,fun hn => False.elim (hn hs),hη⟩,rfl⟩
  refine ⟨fun z => j z + (η / σ : ℝ)*Complex.I,
    ⟨hj.add analyticAt_const,0,fun _ => rfl,?_⟩,?_⟩
  · filter_upwards [hη] with w hw
    rw [ode_shift,hw,← mul_assoc,← Complex.ofReal_mul,mul_div_cancel₀ η hs]
    simp
  funext z
  simp [Flows.Hol.realPart]

end Heat.Helmholtz.Elliptic
