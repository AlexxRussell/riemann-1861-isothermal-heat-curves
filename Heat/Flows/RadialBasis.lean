module

public import Heat.Flows.TransActive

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

/-- Logarithmic radial modes. The frequency zero includes real powers. -/
def basis (α β A₀ B₀ s : ℝ) :=
  exp (α * log s) * (A₀ * cos (β * log s) + B₀ * sin (β * log s))

lemma analytic (hs : 0 < s) (α β A₀ B₀ : ℝ) :
    AnalyticAt ℝ (basis α β A₀ B₀) s := by
  apply ContDiffAt.analyticAt
  unfold basis
  have hn := hs.ne'
  fun_prop

lemma diff (hs : 0 < s) (α β A₀ B₀ : ℝ) :
    HasDerivAt (basis α β A₀ B₀) (basis α β (α*A₀+β*B₀) (α*B₀-β*A₀) s / s) s := by
  have h := Real.hasDerivAt_log hs.ne'
  have k := h.const_mul β
  refine (((h.const_mul α).exp).mul ((k.cos.const_mul A₀).add (k.sin.const_mul B₀))).congr_deriv ?_
  simp only [basis,Pi.add_apply]
  field_simp
  ring

lemma second (hs : 0 < s) (α β A₀ B₀ : ℝ) :
    deriv (deriv (basis α β A₀ B₀)) s =
      (basis α β (α*(α*A₀+β*B₀)+β*(α*B₀-β*A₀))
        (α*(α*B₀-β*A₀)-β*(α*A₀+β*B₀)) s -
        basis α β (α*A₀+β*B₀) (α*B₀-β*A₀) s) / s^2 := by
  let G := basis α β (α*A₀+β*B₀) (α*B₀-β*A₀)
  have he : deriv (basis α β A₀ B₀) =ᶠ[𝓝 s] fun y => G y / y :=
    (isOpen_Ioi.eventually_mem hs).mono fun _ hu => (diff hu α β A₀ B₀).deriv
  rw [he.deriv_eq]
  refine ((diff hs α β (α*A₀+β*B₀) (α*B₀-β*A₀)).div (hasDerivAt_id' s) hs.ne').deriv.trans ?_
  rw [div_mul_cancel₀ _ hs.ne',mul_one]

end RadialModes
end Transnormal
end Heat.Flows
