module

public import Heat.Flows.ConformalPlane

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

namespace Conformal
open Heat.Weighted
variable {ζ j j' : ℂ → ℂ} {D : ℂ} {c : Point} {ρ : ℝ}

def symbol (D : ℂ) (k : ℝ) (w : ℂ) := D * Complex.exp ((k : ℂ)*w)
def primitiveSlope (d k : ℝ) (D : ℂ) (w : ℂ) :=
  (d : ℂ)⁻¹ * Complex.exp (-symbol D k w)

def level (ζ : ℂ → ℂ) (x : Point) := Z x + realOf ζ x
def label (D : ℂ) (k : ℝ) (ζ : ℂ → ℂ) := realOf (symbol D k ∘ ζ)

lemma symbol_nonzero (hD : D ≠ 0) (k : ℝ) (w : ℂ) : symbol D k w ≠ 0 :=
  mul_ne_zero hD (Complex.exp_ne_zero _)

lemma symbol_deriv (D : ℂ) (k : ℝ) (w : ℂ) :
    HasDerivAt (symbol D k) ((k:ℂ)*symbol D k w) w := by
  refine ((((hasDerivAt_id' w).const_mul (k : ℂ)).cexp).const_mul D).congr_deriv ?_
  unfold symbol
  ring

lemma primitive_nonzero (hd : 0 < d) (k : ℝ) (D w : ℂ) :
    primitiveSlope d k D w ≠ 0 :=
  mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr hd.ne')) (Complex.exp_ne_zero _)

structure Branch (B : Set Point) (d k : ℝ) (D : ℂ) (ζ : ℂ → ℂ) : Prop where
  dom : IsOpen B
  scale : 0 < d
  frequency : k ≠ 0
  amplitude : D ≠ 0
  analytic : ∀ x ∈ B, AnalyticAt ℂ ζ (plane x)
  slope : ∀ x ∈ B, deriv ζ (plane x) = (d:ℂ) * Complex.exp (symbol D k (ζ (plane x)))

/-- A single analytic inverse branch of the primitive in the statement. -/
structure Inverse (B : Set Point) (d k : ℝ) (D : ℂ) (F ζ : ℂ → ℂ) : Prop where
  dom : IsOpen B
  scale : 0 < d
  frequency : k ≠ 0
  amplitude : D ≠ 0
  primitive : ∀ w, HasDerivAt F (primitiveSlope d k D w) w
  analytic : ∀ x ∈ B, AnalyticAt ℂ ζ (plane x)
  inverse : ∀ x ∈ B, ∀ᶠ z in 𝓝 (plane x), F (ζ z) = z

variable {F₀ : ℂ → ℂ}

theorem Inverse.branch (h : Inverse B d k D F₀ ζ) : Branch B d k D ζ := by
  refine ⟨h.dom,h.scale,h.frequency,h.amplitude,h.analytic,?_⟩
  intro y hy
  have he := (h.primitive _).comp (plane y) (h.analytic _ hy).differentiableAt.hasDerivAt
  have hh := he.unique ((hasDerivAt_id' (plane y)).congr_of_eventuallyEq (h.inverse _ hy))
  have hz := primitive_nonzero h.scale k D (ζ (plane y))
  apply mul_left_cancel₀ hz
  rw [hh,primitiveSlope,Complex.exp_neg]
  have hd := Complex.ofReal_ne_zero.mpr h.scale.ne'
  field_simp

end Conformal
end Translation
end Transnormal
end Heat.Flows
