module

public import Heat.Flows.ShearGaugeChart

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed

namespace Spatial
open Heat.Helmholtz FiniteHeat
open Heat.Helmholtz.Null (germ germ_eq germ_ne germ_zero germ_add germ_mul Frac)
variable {o : Point} {r s f g q c : Scalar} {B U : Set Point} {I : Set ℝ} {u : ℝ → Scalar}

open Transnormal Quadratic
variable {A : Labels → Point} {W V : Labels → Labels} {v : Point}
  {a b : ℝ → ℝ} {x y p : Point} {ρ : ℝ}

namespace Directed
variable {F G : ℝ → ℝ} {J : Set ℝ} {t k : ℝ}

variable (h : Directed B r s A W V a b)
include h

lemma varying (H : Clock a F (r '' B)) : TranslationODE.Spatial.Varying B (F ∘ r) := by
  obtain ⟨x,hx,_⟩ := h.active
  unfold TranslationODE.Spatial.Varying
  by_contra! hh
  let c := speed (F ∘ r) x
  let g := fun t => c * a t ^ 2
  have hf : ∀ y ∈ B, speed r y = g (r y) := by
    intro y hy
    have hc : c = speed (F ∘ r) y := hh x hx y hy
    rw [H.metric hy (h.first _ hy)] at hc
    unfold g
    rw [hc,mul_right_comm,← mul_pow,H.velocity _ (mem_image_of_mem _ hy),one_pow,one_mul]
  apply h.nonnormal _ hx
  refine ⟨speed_analytic (h.first _ hx),?_⟩
  filter_upwards [h.dom.eventually_mem hx] with y hy v hv
  have hg : AnalyticAt ℝ g (r y) := analyticAt_const.mul ((h.left _ (mem_image_of_mem _ hy)).pow 2)
  have he : speed r =ᶠ[𝓝 y] g ∘ r := (h.dom.eventually_mem hy).mono hf
  rw [D_congr _ he,D_grad _ (hg.comp (h.first _ hy)),
    Weighted.grad_scalar (h.first _ hy).differentiableAt hg.differentiableAt,
    smul_dotProduct,hv,smul_zero]

end Directed
end Spatial
end Moving
end Heat.Flows
