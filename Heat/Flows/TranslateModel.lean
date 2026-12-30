module

public import Heat.Flows.TransOrthogonal
public import Heat.Flows.FiniteFlow
public import Heat.Flows.Temporal
public import Heat.Flows.PolarExample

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

/-- The only affine function equal to an affine function times a
nonconstant real exponential on a germ is zero. -/
lemma independent (hk : k ≠ 0) (he : ∀ᶠ y in 𝓝 t,
    α + y*β = exp (k*y) * (γ + y*δ)) : α = 0 ∧ β = 0 ∧ γ = 0 ∧ δ = 0 := by
  have h₁ : AnalyticOnNhd ℝ (fun y : ℝ => α + y*β) univ := by
    intro x _
    apply ContDiffAt.analyticAt
    fun_prop
  have h₂ : AnalyticOnNhd ℝ (fun y : ℝ => exp (k*y)*(γ+y*δ)) univ := by
    intro x _
    apply ContDiffAt.analyticAt
    fun_prop
  have hh (x : ℝ) : α + x*β = exp (k*x)*(γ+x*δ) :=
    h₁.eqOn_of_preconnected_of_eventuallyEq h₂ isPreconnected_univ (mem_univ t) he (mem_univ x)
  have hz : exp k ≠ 1 := fun hh => hk (Real.exp_injective (hh.trans Real.exp_zero.symm))
  have h (y : ℝ) : (α+(y+2)*β) - 2*exp k*(α+(y+1)*β) + exp k^2*(α+y*β) = 0 := by
    simp only [hh,mul_add,mul_two,mul_one,exp_add]
    ring
  have hb : β = 0 :=
    (mul_eq_zero.mp (show (exp k-1)^2*β = 0 by linear_combination h 1 - h 0)).resolve_left
      (pow_ne_zero _ (sub_ne_zero.mpr hz))
  have ha : α = 0 := by
    specialize h 0
    rw [hb] at h
    exact (mul_eq_zero.mp (show (exp k-1)^2*α = 0 by linear_combination h)).resolve_left
      (pow_ne_zero _ (sub_ne_zero.mpr hz))
  have hc : γ = 0 := by simpa [ha] using (hh 0).symm
  exact ⟨ha,hb,hc,by simpa [ha,hb,hc] using (hh 1).symm⟩

/-- First coordinate is the null label. The second is the coordinate
along which the pure second derivative must vanish. -/
def reduceAt (A : Labels → Point) (W : Labels → Labels)
    (s y L₁ L₂ M M₁ M₂ : ℝ) : ℝ :=
  (L₂+y*M₂)*A ![s,y] 0 + 2*M₁*A ![s,y] 1 +
    W ![s,y] 0 * (L₁+y*M₁) + W ![s,y] 1 * M

def generator (d μ : ℝ) (v : Coeff 4) : Coeff 4 :=
  ![0,d*(v 1-2*v 3),0,μ*v 3]

def form (z : ℝ → ℝ) (v : Coeff 4) (s y : ℝ) :=
  v 0 + v 1*s + y*(v 2+v 3*z s)

/-- The two translation models share a four-dimensional invariant space.
The first has a diagonal generator and the second has a Jordan block. -/
structure Model where
  metric : Labels → Point
  drift : Labels → Labels
  shape : ℝ → ℝ
  slope : ℝ
  rate : ℝ
  tailRate : ℝ
  compatible : rate = 0 ∨ rate = tailRate
  analytic : ∀ x, AnalyticAt ℝ shape x
  regular : ∀ x, deriv shape x ≠ 0
  equation : ∀ x, deriv (deriv shape) x = slope * deriv shape x
  force : ∀ s t L₁ L₂ M M₁ M₂ α β : ℝ,
    (∀ᶠ y in 𝓝 t, α + y*β = reduceAt metric drift s y L₁ L₂ M M₁ M₂) →
      L₂ = 0 ∧ M₂ = slope*M₁
  project : ∀ (s y : ℝ) (v : Coeff 4), reduceAt metric drift s y (v 1) 0 (v 2 + v 3*shape s)
    (v 3*deriv shape s) (v 3*deriv (deriv shape) s) =
      form shape (generator rate tailRate v) s y

end Translation
end Transnormal
end Heat.Flows
