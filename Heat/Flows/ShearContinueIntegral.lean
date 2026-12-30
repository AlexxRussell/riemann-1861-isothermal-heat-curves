module

public import Heat.Flows.ShearContinueLaw

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed

namespace Spatial
open Heat.Helmholtz FiniteHeat
open Heat.Helmholtz.Null (germ germ_eq germ_ne germ_zero germ_add germ_mul Frac)
variable {o : Point} {r s f g q c : Scalar} {B U : Set Point} {I : Set ℝ} {u : ℝ → Scalar}

open Transnormal Quadratic
variable {A : Labels → Point} {W V : Labels → Labels} {v : Point}
  {a b : ℝ → ℝ} {x y p : Point} {ρ : ℝ}

namespace Directed
variable {F G : ℝ → ℝ} {J : Set ℝ} {t k : ℝ}

variable {δ d l : ℝ} {C D : ℝ → ℝ}

/-- A globally regular analytic replacement for the first label. -/
structure Parameter (G : ℝ → ℝ) (J : Set ℝ) : Prop where
  analytic : AnalyticOnNhd ℝ G J
  ne : ∀ t ∈ J, deriv G t ≠ 0
  inj : InjOn G J

lemma first_integral (ho : IsOpen J) (hc : IsPreconnected J)
    (ha : AnalyticOnNhd ℝ a J) (hd : Surface.Gauge J C D)
    (hl : ∀ t ∈ J, deriv a t = a t * C t - k) :
    ∀ x ∈ J, ∀ y ∈ J,
      deriv D x * a x + k*D x = deriv D y * a y + k*D y := by
  apply constant_on_interval (f := fun x => deriv D x*a x+k*D x) ho hc
  intro x hx
  have hD := hd.analytic _ hx
  apply (((hD.deriv.differentiableAt.hasDerivAt).mul
    (ha _ hx).differentiableAt.hasDerivAt).add
    (hD.differentiableAt.hasDerivAt.const_mul k)).congr_deriv
  rw [hl _ hx]
  linear_combination a x * hd.equation x hx

end Directed
end Spatial
end Moving
end Heat.Flows
