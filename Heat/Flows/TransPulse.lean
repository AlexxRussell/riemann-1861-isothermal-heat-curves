module

public import Heat.Flows.TransWave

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


variable {κ : ℝ} {g : ℝ → ℝ}

/-- A caloric polynomial with a strictly quadratic radial derivative
in time, used to separate two radial modes with the same exponent. -/
def pulse (κ t s : ℝ) :=
  s^6 + 6*(5+κ)*t*s^4 + 12*(5+κ)*(3+κ)*t^2*s^2 + 8*(5+κ)*(3+κ)*(1+κ)*t^3

lemma pulse_good (κ : ℝ) : Good J I (pulse κ) := by
  constructor
  · intro t _ s _
    apply ContDiffAt.analyticAt
    unfold pulse
    fun_prop
  intro t _ s _
  unfold Function.uncurry pulse
  fun_prop

lemma pulse_space (κ t s : ℝ) : deriv (pulse κ t) s =
    6*s^5 + 24*(5+κ)*t*s^3 + 24*(5+κ)*(3+κ)*t^2*s := by
  have h := hasDerivAt_id' s
  refine ((((h.fun_pow 6).add ((h.fun_pow 4).const_mul (6*(5+κ)*t))).add
    ((h.fun_pow 2).const_mul (12*(5+κ)*(3+κ)*t^2))).add_const
    (8*(5+κ)*(3+κ)*(1+κ)*t^3)).deriv.trans ?_
  norm_num
  ring

lemma pulse_second (κ t s : ℝ) : deriv (deriv (pulse κ t)) s =
    30*s^4 + 72*(5+κ)*t*s^2 + 24*(5+κ)*(3+κ)*t^2 := by
  rw [funext (pulse_space κ t)]
  have h := hasDerivAt_id' s
  refine ((((h.fun_pow 5).const_mul 6).add
    ((h.fun_pow 3).const_mul (24*(5+κ)*t))).add
    (h.const_mul (24*(5+κ)*(3+κ)*t^2))).deriv.trans ?_
  norm_num
  ring

lemma pulse_time (κ t s : ℝ) : time (pulse κ) t s =
    6*(5+κ)*s^4 + 24*(5+κ)*(3+κ)*t*s^2 + 24*(5+κ)*(3+κ)*(1+κ)*t^2 := by
  have h := hasDerivAt_id' t
  refine (((((h.const_mul (6*(5+κ))).mul_const (s^4)).const_add (s^6)).add
    (((h.fun_pow 2).const_mul (12*(5+κ)*(3+κ))).mul_const (s^2))).add
    ((h.fun_pow 3).const_mul (8*(5+κ)*(3+κ)*(1+κ)))).deriv.trans ?_
  norm_num
  ring

lemma pulse_equation (hg : s * g s = κ) (t : ℝ) :
    time (pulse κ) t s = radial g (pulse κ t) s := by
  rw [radial,pulse_space,pulse_second,pulse_time]
  linear_combination -(6*s^4 + 24*(5+κ)*t*s^2 + 24*(5+κ)*(3+κ)*t^2) * hg

end Transnormal
end Heat.Flows
