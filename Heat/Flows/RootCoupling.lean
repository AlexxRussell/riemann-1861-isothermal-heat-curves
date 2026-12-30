module

public import Heat.Flows.RootEvolution

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Split
open Quadratic Thermal Bivariate
open scoped ContDiff

namespace Root

variable {U : Set Labels} {I : Set ℝ} {F G : Profile} {f g : Labels → ℝ}
    {z : Labels} {i j : Fin 2} {t r : ℝ} {J : Set ℝ} {W V : ℝ → ℝ → ℝ}

variable {a b : ℝ → ℝ} {c d k s : ℝ}

variable {p q ℓ m : ℝ} {α β : ℝ → ℝ}


/-- A function of x plus a function of y cannot contain x*C(y)
unless C is constant. Differentiability of the x term follows locally
from the equation itself. -/
lemma coupling (ho : IsOpen U) (hc : IsConnected U) (hk : k ≠ 0)
    {C : ℝ → ℝ} (he : ∀ z ∈ U, a (z 0) + b (z 1) = k*z 0*C (z 1))
    (hr : r ∈ proj 1 U) (hs : s ∈ proj 1 U) : C r = C s := by
  have h (z) (hz : z ∈ U) : deriv a (z 0) = k*C (z 1) := by
    have hv : ∀ᶠ y in 𝓝 (z 0), Function.update z 0 y ∈ U :=
      (update_analytic z 0 (z 0)).continuousAt.eventually (ho.eventually_mem (by simpa using hz))
    have hg : a =ᶠ[𝓝 (z 0)] fun y => k*y*C (z 1)-b (z 1) := by
      filter_upwards [hv] with y hy
      simpa using eq_sub_of_add_eq (he _ hy)
    have hd : HasDerivAt (fun y => k*y*C (z 1)-b (z 1)) (k*C (z 1)) (z 0) := by
      compute_derivative
    exact (hd.congr_of_eventuallyEq hg).deriv
  obtain ⟨x,hx⟩ := (proj_connected 0 hc).nonempty
  obtain ⟨_,h'⟩ := two_constants (a := deriv a) (b := fun y => k*C y) ho hc.isPreconnected h hx
  exact mul_left_cancel₀ hk ((h' r hr).trans (h' s hs).symm)

def sq (p q y : ℝ) := p*y+q*y^2
def slope (p q y : ℝ) := p+2*q*y
def curve (α β : ℝ → ℝ) (t y : ℝ) := sq (α t) (β t) y

lemma sq_deriv (p q y : ℝ) : HasDerivAt (sq p q) (slope p q y) y := by
  unfold sq slope
  compute_derivative

lemma slope_deriv (p q y : ℝ) : HasDerivAt (slope p q) (2*q) y := by
  unfold slope
  compute_derivative

lemma sq_first (p q : ℝ) : deriv (sq p q) = slope p q :=
  funext fun y => (sq_deriv p q y).deriv

lemma sq_second (p q y : ℝ) : deriv (deriv (sq p q)) y = 2*q := by
  rw [sq_first,(slope_deriv p q y).deriv]

lemma integrate_twice (ho : IsOpen J) (hc : IsPreconnected J)
    (ha : AnalyticOnNhd ℝ a J) (hr : r ∈ J)
    (hp : deriv a r = slope p q r) (hq : ∀ x ∈ J, deriv (deriv a) x = 2*q)
    (hs : s ∈ J) : a s = a r - sq p q r + sq p q s := by
  have hd (x) (hx : x ∈ J) : HasDerivAt (fun x => deriv a x - slope p q x) 0 x :=
    (((ha x hx).deriv.differentiableAt.hasDerivAt.sub
      (slope_deriv p q x))).congr_deriv (sub_eq_zero.mpr (hq x hx))
  have hf (x) (hx : x ∈ J) : deriv a x = slope p q x := by
    have h := constant_on_interval ho hc hd x hx r hr
    exact sub_eq_zero.mp (h.trans (sub_eq_zero.mpr hp))
  have hg (x) (hx : x ∈ J) : HasDerivAt (fun x => a x - sq p q x) 0 x :=
    ((ha x hx).differentiableAt.hasDerivAt.sub
      (sq_deriv p q x)).congr_deriv (sub_eq_zero.mpr (hf x hx))
  exact sub_eq_iff_eq_add.mp (constant_on_interval ho hc hg s hs r hr)

end Root
end Split
end Heat.Flows
