module

public import Heat.Flows.ObliqueMix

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

variable {R S T₀ : Row} {K : Data}

lemma patch (h : Patch B b) (ho : IsOpen U) (hs : U ⊆ B) : Patch U b :=
  ⟨⟨ho,h.first.mono hs,h.second.mono hs,fun _ hy => h.reg _ (hs hy),
    fun _ hy => h.unit _ (hs hy),fun _ hy => h.perpendicular _ (hs hy),
    fun _ hy => h.drift _ (hs hy),h.analytic.mono (image_mono hs),
    fun V hv => h.varies V (hv.trans hs)⟩,fun _ hy => h.positive _ (hs hy)⟩

lemma Drift.local_data (h : Drift B b C D) (hx : x ∈ B) (hc : step e₁ C (pair r b x) ≠ 0) :
    ∃ (K : Data) (y : Point), y ∈ B ∧ K.analytic (b y) ∧ K.mix (b y) ≠ 0 ∧
      ∀ᶠ z in 𝓝 y, K.correct b z := by
  obtain ⟨y,hy,R,S,T₀,ht,hd⟩ := h.regular hx hc
  have hb := (h.second _ hy).continuousAt
  refine ⟨data R S T₀,y,hy,ht.analytic hd,ht.mix hd,?_⟩
  filter_upwards [ht.near hb,hb.eventually (ht.det_analytic.continuousAt.eventually_ne hd)]
    with z hz hn
  exact hz.correct hn

lemma vertical_comp (hb : AnalyticAt ℝ b x) (hh : AnalyticAt ℝ H (b x)) :
    verticalSq (H ∘ b) x = deriv H (b x) ^ 2 * verticalSq b x := by
  rw [verticalSq,coord_scalar hb.differentiableAt hh.differentiableAt,mul_pow]
  rfl

lemma angular_comp (hb : AnalyticAt ℝ b x) (hh : AnalyticAt ℝ H (b x)) :
    angularSq (H ∘ b) x = deriv H (b x) ^ 2 * angularSq b x := by
  rw [angularSq,vertical_comp hb hh,angularSq,width,width,
    grad_scalar hb.differentiableAt hh.differentiableAt,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,smul_eq_mul]
  ring

lemma axial_comp (hb : AnalyticAt ℝ b x) (hh : AnalyticAt ℝ H (b x)) :
    axial (H ∘ b) x = deriv (deriv H) (b x) * verticalSq b x + deriv H (b x) * axial b x := by
  have he : coordinate 2 (H ∘ b) =ᶠ[𝓝 x] fun y => (deriv H ∘ b) y * coordinate 2 b y := by
    filter_upwards [hb.eventually_analyticAt,hb.continuousAt.eventually hh.eventually_analyticAt]
      with z hz hv
    exact coord_scalar hz.differentiableAt hv.differentiableAt 2
  have hs : AnalyticAt ℝ (coordinate 2 b) x := anaCoord (anaGrad hb) 2
  rw [axial,coord_congr he 2,coord_mul (hh.deriv.comp hb).differentiableAt hs.differentiableAt,
    coord_scalar hb.differentiableAt hh.deriv.differentiableAt,Function.comp_apply,
    verticalSq,axial]
  ring

lemma circle_comp (hb : AnalyticAt ℝ b x) (hh : AnalyticAt ℝ H (b x)) :
    circle (H ∘ b) x = deriv (deriv H) (b x) * angularSq b x + deriv H (b x) * circle b x := by
  rw [circle,lap_scalar hb.contDiffAt hh.contDiffAt,axial_comp hb hh,angularSq,width,circle]
  ring

end Oblique
end Circular
end Transnormal
end Heat.Flows
