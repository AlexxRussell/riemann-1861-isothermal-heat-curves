module

public import Heat.Flows.CircularProfile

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

namespace Circular
open Heat.Weighted Surface
variable {k l : ℝ} {C D : Labels → ℝ} {c d : ℝ → ℝ} {y : Point}

variable {θ : Scalar} {μ ν η ε : ℝ}
local notation "z₀" => Heat.Weighted.Z

lemma vertical_step (h : Polar.Branch B θ) (hx : x ∈ B)
    (hf : AnalyticAt ℝ F (pair θ z₀ x)) :
    coordinate 2 (F ∘ pair θ z₀) x = step e₂ F (pair θ z₀ x) := by
  change gradient _ x 2 = _
  rw [grad_chain (h.ana _ hx).differentiableAt (z_analytic _).differentiableAt hf.differentiableAt,
    h.grad hx,z_grad]
  simp [step]

lemma vertical_law (h : Polar.Branch B θ) (hx : x ∈ B)
    (hf : AnalyticAt ℝ F (pair θ z₀ x)) (he : b =ᶠ[𝓝 x] F ∘ pair θ z₀) :
    axial b x = step e₂ (step e₂ F) (pair θ z₀ x) := by
  have hc := pair_continuous (h.ana _ hx).continuousAt (z_analytic x).continuousAt
  have hh : coordinate 2 b =ᶠ[𝓝 x] step e₂ F ∘ pair θ z₀ := by
    filter_upwards [h.dom.mem_nhds hx,hc.eventually hf.eventually_analyticAt,
      eventually_eventually_nhds.mpr he] with y hy h₁ h₂
    exact (coord_congr h₂ 2).trans (vertical_step h hy h₁)
  exact (coord_congr hh 2).trans (vertical_step h hx (step_analytic hf e₂))

lemma angular_law (h : Polar.Branch B θ) (hx : x ∈ B)
    (hf : AnalyticAt ℝ F (pair θ z₀ x)) (he : b =ᶠ[𝓝 x] F ∘ pair θ z₀) :
    circle b x = step e₁ (step e₁ F) (pair θ z₀ x) := by
  have hv : gradient θ x ⬝ᵥ gradient z₀ x = 0 := by
    simp [h.grad hx,z_grad]
  have hw : gradient z₀ x ⬝ᵥ gradient z₀ x = 1 := by simp [z_grad]
  have hd : Heat.Flows.drift θ z₀ x = 0 := by
    rw [Heat.Flows.drift,pair,h.harmonic hx,lap_Z]
    funext i
    fin_cases i <;> rfl
  have hr := h.away _ hx
  rw [circle,vertical_law h hx hf he,lap_congr he,
    lap_chain (h.ana _ hx).contDiffAt (smooth_Z _) hf.contDiffAt,gram,h.norm hx,hv,hw,
    normal_steps hf,hd,map_zero,add_zero]
  simp only [dot₃,cons_val,mul_zero,mul_one,add_zero,add_sub_cancel_right]
  field_simp

end Circular
end Transnormal
end Heat.Flows
