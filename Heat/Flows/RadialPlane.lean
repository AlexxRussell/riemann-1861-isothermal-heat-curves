module

public import Heat.Flows.RadialPositive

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


namespace RadialModes
variable {κ μ ν η α β δ A₀ B₀ : ℝ} {l m n : ℝ → ℝ}

def planeTerm (μ δ ν t s : ℝ) := s^5 + 20*t*s^3 + 60*t^2*s + (δ*exp (μ*t) + ν*t)
def planeMode (μ t : ℝ) (_ : ℝ) := exp (μ*t)

lemma plane_valid (μ δ ν : ℝ) :
    Good J I (planeTerm μ δ ν) ∧ Good J I (planeMode μ) := by
  refine ⟨⟨?_,?_⟩,Good.temporal (g := fun t => exp (μ*t)) (fun _ _ => by fun_prop)⟩
  · intro t _ s _
    apply ContDiffAt.analyticAt
    unfold planeTerm
    fun_prop
  intro t _ s _
  unfold Function.uncurry planeTerm
  fun_prop

lemma plane_space (μ δ ν t s : ℝ) :
    deriv (planeTerm μ δ ν t) s = 5*s^4 + 60*t*s^2 + 60*t^2 := by
  have h := hasDerivAt_id' s
  refine ((((h.fun_pow 5).add ((h.fun_pow 3).const_mul (20*t))).add
    (h.const_mul (60*t^2))).add_const (δ*exp (μ*t)+ν*t)).deriv.trans ?_
  norm_num
  ring

lemma plane_second (μ δ ν t s : ℝ) :
    deriv (deriv (planeTerm μ δ ν t)) s = 20*s^3 + 120*t*s := by
  rw [funext (plane_space μ δ ν t)]
  have h := hasDerivAt_id' s
  refine ((((h.fun_pow 4).const_mul 5).add
    ((h.fun_pow 2).const_mul (60*t))).add_const (60*t^2)).deriv.trans ?_
  norm_num
  ring

lemma plane_time (μ δ ν t s : ℝ) :
    time (planeTerm μ δ ν) t s = 20*s^3 + 120*t*s + δ*μ*exp (μ*t) + ν := by
  have h := hasDerivAt_id' t
  refine (((((h.const_mul 20).mul_const (s^3)).const_add (s^5)).add
    (((h.fun_pow 2).const_mul 60).mul_const s)).add
    ((((h.const_mul μ).exp).const_mul δ).add (h.const_mul ν))).deriv.trans ?_
  norm_num
  ring

end RadialModes
end Transnormal
end Heat.Flows
