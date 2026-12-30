module

public import Heat.Flows.ObliqueVariation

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

namespace Oblique
variable {α β γ δ ρ σ τ : ℝ} {θ : Scalar}
  {P Q T G H : ℝ → ℝ}

variable {N : Relations}

local notation "z₀" => Heat.Weighted.Z
variable {G₀ : Labels → ℝ} {v q : Labels}

lemma vertical_eq (h : Polar.Branch B θ) (hx : x ∈ B)
    (hf : AnalyticAt ℝ F (pair θ z₀ x)) (he : b =ᶠ[𝓝 x] F ∘ pair θ z₀) :
    verticalSq b x = step e₂ F (pair θ z₀ x)^2 := by
  rw [verticalSq,coord_congr he,vertical_step h hx hf]

lemma angular_eq (h : Polar.Branch B θ) (hx : x ∈ B)
    (hf : AnalyticAt ℝ F (pair θ z₀ x)) (he : b =ᶠ[𝓝 x] F ∘ pair θ z₀) :
    angularSq b x = step e₁ F (pair θ z₀ x)^2 := by
  have hv : gradient θ x ⬝ᵥ gradient z₀ x = 0 := by simp [h.grad hx,z_grad]
  have hw : gradient z₀ x ⬝ᵥ gradient z₀ x = 1 := by simp [z_grad]
  have hr := h.away _ hx
  rw [angularSq,vertical_eq h hx hf he,width,grad_congr he,
    grad_chain (h.ana _ hx).differentiableAt (z_analytic _).differentiableAt hf.differentiableAt]
  simp only [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    dotProduct_comm (gradient z₀ x) (gradient θ x),h.norm hx,hw,hv,mul_zero,mul_one,add_zero,
    zero_add,step]
  field_simp
  ring

structure Jets (N : Relations) (F : Labels → ℝ) (p : Labels) : Prop where
  squared : step e₁ F p ^ 2 = N.p (F p) * step e₂ F p ^ 2 + N.t (F p)
  angle : step e₁ (step e₁ F) p = N.m (F p) * step e₂ F p ^ 2 + N.n (F p)
  height : step e₂ (step e₂ F) p = N.l (F p)

structure Local (N : Relations) (F : Labels → ℝ) (p : Labels) : Prop where
  analytic : AnalyticAt ℝ F p
  smooth : N.smooth (F p)
  eqs : ∀ᶠ q in 𝓝 p, Jets N F q

lemma Local.near (h : Local N F p) : ∀ᶠ q in 𝓝 p, Local N F q := by
  filter_upwards [h.analytic.eventually_analyticAt,h.analytic.continuousAt.eventually h.smooth.near,
    eventually_eventually_nhds.mpr h.eqs] with y h₁ h₂ h₃
  exact ⟨h₁,h₂,h₃⟩

lemma Region.local_chart (h : Region B b N) (hg : Polar.Branch B θ) (hx : x ∈ B) :
    ∃ F : Labels → ℝ, Local N F (pair θ z₀ x) ∧ b =ᶠ[𝓝 x] F ∘ pair θ z₀ := by
  obtain ⟨F,hf,he⟩ := h.profile hg hx
  refine ⟨F,⟨hf,?_,?_⟩,he⟩
  · rw [show F (pair θ z₀ x) = b x from he.self_of_nhds.symm]
    exact h.smooth _ hx
  have hc := pair_continuous (hg.ana _ hx).continuousAt (z_analytic x).continuousAt
  apply recover_identity (P := Jets N F) (hg.ana _ hx) (z_analytic x) (regular_angle hg hx)
  filter_upwards [h.dom.mem_nhds hx,hc.eventually hf.eventually_analyticAt,
    eventually_eventually_nhds.mpr he] with y hy hy' hu
  obtain ⟨h₁,h₂,h₃⟩ := h.laws _ hy
  rw [angular_eq hg hy hy' hu,vertical_eq hg hy hy' hu,hu.self_of_nhds] at h₁
  rw [angular_law hg hy hy' hu,vertical_eq hg hy hy' hu,hu.self_of_nhds] at h₂
  rw [vertical_law hg hy hy' hu,hu.self_of_nhds] at h₃
  exact ⟨h₁,h₂,h₃⟩

end Oblique
end Circular
end Transnormal
end Heat.Flows
