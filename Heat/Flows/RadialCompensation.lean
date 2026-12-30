module

public import Heat.Flows.RadialHomogeneous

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

def compensation (α β s : ℝ) := -(α * log s + β/2 * log s ^ 2)

lemma compensation_analytic (hs : 0 < s) (α β : ℝ) :
    AnalyticAt ℝ (compensation α β) s := by
  have hn := hs.ne'
  apply ContDiffAt.analyticAt
  unfold compensation
  fun_prop

lemma compensation_diff (hs : 0 < s) (α β : ℝ) :
    HasDerivAt (compensation α β) (-(α + β*log s)/s) s := by
  have h := Real.hasDerivAt_log hs.ne'
  refine ((h.const_mul α).add ((h.fun_pow 2).const_mul (β/2))).neg.congr_deriv ?_
  norm_num
  field_simp

lemma compensation_lap (hs : 0 < s) (κ α β : ℝ) :
    radial (fun r => κ/r) (compensation α β) s =
      -((κ-1)*(α+β*log s)+β)/s^2 := by
  have hh : deriv (compensation α β) =ᶠ[𝓝 s] fun r => -(α+β*log r)/r :=
    (isOpen_Ioi.eventually_mem hs).mono fun _ hu => (compensation_diff hu α β).deriv
  have he := ((((((Real.hasDerivAt_log hs.ne').const_mul β).const_add α).neg).div
    (hasDerivAt_id' s) hs.ne').congr_of_eventuallyEq hh).deriv
  rw [radial,he,hh.self_of_nhds]
  simp only [Pi.neg_apply]
  field_simp
  ring

def offset (κ α β ν t s : ℝ) := wave κ t s + (compensation α β s + ν*t)

lemma offset_good (hp : ∀ s ∈ J, 0 < s) (κ α β ν : ℝ) : Good J I (offset κ α β ν) :=
  (wave_good κ).add ((Good.static (g := compensation α β)
    (fun _ hy => compensation_analytic (hp _ hy) _ _)).add
      (Good.temporal (g := fun r => ν*r) (fun _ _ => by fun_prop)))

end RadialModes
end Transnormal
end Heat.Flows
