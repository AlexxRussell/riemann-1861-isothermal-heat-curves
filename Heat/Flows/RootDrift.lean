module

public import Heat.Flows.RootTriangular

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


lemma sub_error (hw : Good J I W) (hv : Good J I V) (ht : t ∈ I) (hr : r ∈ J) :
    errorTerm radius 4 (fun t x => W t x - V t x) t r =
      errorTerm radius 4 W t r - errorTerm radius 4 V t r := by
  have hw' := hw.spatial _ ht _ hr
  have hv' := hv.spatial _ ht _ hr
  have e : deriv (fun x => W t x - V t x) =ᶠ[𝓝 r] fun x => deriv (W t) x - deriv (V t) x := by
    filter_upwards [hw'.eventually_analyticAt,hv'.eventually_analyticAt] with x hx hy
    exact (hx.differentiableAt.hasDerivAt.sub hy.differentiableAt.hasDerivAt).deriv
  have h₂ : deriv (deriv (fun x => W t x - V t x)) r =
      deriv (deriv (W t)) r - deriv (deriv (V t)) r :=
    ((hw'.deriv.differentiableAt.hasDerivAt.sub
      hv'.deriv.differentiableAt.hasDerivAt).congr_of_eventuallyEq e).deriv
  have h₃ : time (fun t x => W t x - V t x) t r = time W t r - time V t r :=
    ((hw.has_time ht hr).sub (hv.has_time ht hr)).deriv
  unfold errorTerm L
  rw [h₂,h₃,e.self_of_nhds]
  ring

lemma add_error (hw : Good J I W) (hv : Good J I V) (ht : t ∈ I) (hr : r ∈ J) :
    errorTerm radius 4 (fun t x => W t x + V t x) t r =
      errorTerm radius 4 W t r + errorTerm radius 4 V t r := by
  have hh := sub_error (hw.add hv) hv ht hr
  simp only [add_sub_cancel_right] at hh
  exact (eq_sub_iff_add_eq.mp hh).symm

def linear (s d ℓ p q t : ℝ) := p + (t-s)*speed d ℓ q

lemma linear_deriv (s d ℓ p q t : ℝ) :
    HasDerivAt (linear s d ℓ p q) (speed d ℓ q) t := by
  unfold linear
  compute_derivative

lemma Triangular.explicit (h : Triangular U I d k ℓ m W α β)
    (ha : Smooth I α) (hb : Smooth I β) (hi : IsOpen I) (hj : IsPreconnected I)
    (hs : s ∈ I) (ht : t ∈ I) : α t = linear s d ℓ (α s) (β s) t ∧ β t = β s := by
  have he (t) (ht : t ∈ I) : β t = β s :=
    constant_on_interval hi hj (fun t ht =>
      ((hb _ ht).differentiableAt (by simp)).hasDerivAt.congr_deriv (h.top _ ht)) t ht s hs
  have hd (t) (ht : t ∈ I) :
      HasDerivAt (fun t => α t - linear s d ℓ (α s) (β s) t) 0 t := by
    apply (((ha _ ht).differentiableAt (by simp)).hasDerivAt.sub
      (linear_deriv s d ℓ (α s) (β s) t)).congr_deriv
    rw [h.middle _ ht,he _ ht,sub_self]
  refine ⟨sub_eq_zero.mp ?_,he _ ht⟩
  rw [constant_on_interval hi hj hd t ht s hs]
  simp [linear]

end Root
end Split
end Heat.Flows
