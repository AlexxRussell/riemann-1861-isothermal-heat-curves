module

public import Heat.Flows.SplitColumn

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Split
open Quadratic Thermal Bivariate
open scoped ContDiff

variable {U : Set Labels} {I : Set ℝ} {F G : Profile} {f g : Labels → ℝ}
    {z : Labels} {i j : Fin 2} {t r : ℝ} {J : Set ℝ} {W V : ℝ → ℝ → ℝ}

variable {a b : ℝ → ℝ} {c d k s : ℝ}


def adjust (d : ℝ) (W V : ℝ → ℝ → ℝ) (t x : ℝ) := W t x + d*t*V t x

lemma Good.adjusted (hw : Good J I W) (hv : Good J I V) (d : ℝ) :
    Good J I (adjust d W V) :=
  hw.add ((Good.temporal (g := fun t => d*t) (fun _ _ => by fun_prop)).mul hv)

lemma adjust_inverse (d : ℝ) (W V : ℝ → ℝ → ℝ) :
    adjust d (adjust (-d) W V) V = W := by
  funext t x
  unfold adjust
  ring

lemma adjust_space (hw : AnalyticAt ℝ (W t) r) (hv : AnalyticAt ℝ (V t) r) :
    L a c (adjust d W V t) r = L a c (W t) r + d*t * L a c (V t) r := by
  have h₁ : deriv (adjust d W V t) =ᶠ[𝓝 r] fun y => deriv (W t) y + d*t*deriv (V t) y := by
    filter_upwards [hw.eventually_analyticAt,hv.eventually_analyticAt] with y hy hz
    exact (hy.differentiableAt.hasDerivAt.add (hz.differentiableAt.hasDerivAt.const_mul _)).deriv
  have h₂ : deriv (deriv (adjust d W V t)) r =
      deriv (deriv (W t)) r + d*t * deriv (deriv (V t)) r :=
    ((hw.deriv.differentiableAt.hasDerivAt.add
      (hv.deriv.differentiableAt.hasDerivAt.const_mul _)).congr_of_eventuallyEq h₁).deriv
  unfold L
  rw [h₂,h₁.self_of_nhds]
  ring

lemma adjust_time (hw : Good J I W) (hv : HeatOn J I a (c+2*k) V) (hd : d*k = 0)
    (ht : t ∈ I) (hx : r ∈ J) :
    time (adjust d W V) t r - L a c (adjust d W V t) r =
      time W t r - L a c (W t) r + d*V t r := by
  have h : HasDerivAt (fun t : ℝ => d*t) d t := by simpa using (hasDerivAt_id' t).const_mul d
  have he : time (adjust d W V) t r = time W t r + (d*V t r+d*t*L a (c+2*k) (V t) r) :=
    ((hw.has_time ht hx).add (h.mul (hv.has_time ht hx))).deriv
  rw [he,adjust_space (hw.spatial t ht r hx) (hv.good.spatial t ht r hx)]
  unfold L
  linear_combination 2*t*deriv (V t) r*hd

end Split
end Heat.Flows
