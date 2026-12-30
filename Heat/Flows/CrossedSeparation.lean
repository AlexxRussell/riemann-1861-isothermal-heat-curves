module

public import Heat.Flows.TransOrthogonal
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


namespace Crossed
open Heat.Weighted
variable {c : Point} {ρ : ℝ} {θ : Scalar}

/-- The radius and the angle in the perpendicular plane are
nonorthogonal coordinates for the second cylinder branch. -/
def metric (q : Labels) : Point := ![1,sin (q 1)*cos (q 1)/q 0,0]
def driftField (q : Labels) : Labels := ![1/q 0,0]

lemma independent {A B C : ℝ} (h : ∀ᶠ z in 𝓝 s,
    A + z*B = C * (sin z * cos z)) : A = 0 ∧ B = 0 ∧ C = 0 := by
  have h₁ : AnalyticOnNhd ℝ (fun z : ℝ => A + z*B) univ :=
    fun _ _ => analyticAt_const.add (analyticAt_id.mul analyticAt_const)
  have h₂ : AnalyticOnNhd ℝ (fun z : ℝ => C * (sin z * cos z)) univ := by
    intro y _
    apply ContDiffAt.analyticAt
    fun_prop
  have he := h₁.eqOn_of_preconnected_of_eventuallyEq h₂ isPreconnected_univ (mem_univ s) h
  have ha : A = 0 := by simpa using he (mem_univ 0)
  have hb : B = 0 := by
    have hh : π * B = 0 := by simpa [ha] using he (mem_univ π)
    exact (mul_eq_zero.mp hh).resolve_left pi_pos.ne'
  have hc : C * (sin (π/4) * cos (π/4)) = 0 := by
    simpa [ha,hb] using (he (mem_univ (π/4))).symm
  rw [sin_pi_div_four,cos_pi_div_four] at hc
  exact ⟨ha,hb,(mul_eq_zero.mp hc).resolve_right (by positivity)⟩

lemma reduced (hl : AnalyticAt ℝ (L t) (p 0)) (hm : AnalyticAt ℝ (M t) (p 0)) :
    LineChart.reduce metric driftField (affine L M t) p =
      radial (fun r => 1/r) (L t) (p 0) + p 1 * radial (fun r => 1/r) (M t) (p 0) +
        2 * deriv (M t) (p 0) / p 0 * (sin (p 1)*cos (p 1)) := by
  obtain ⟨he,hf⟩ := affine_jet hl hm (1/p 0) 0
  unfold LineChart.reduce Split.affine driftField
  rw [he,hf]
  simp only [metric,radial,dot₃,cons_val]
  ring

end Crossed
end Transnormal
end Heat.Flows
