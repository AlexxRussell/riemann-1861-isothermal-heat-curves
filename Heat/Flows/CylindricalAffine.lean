module

public import Heat.Flows.CylindricalGerm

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

variable {P Q : Labels → ℝ} {H : ℝ → ℝ} {o : Point} {ρ : ℝ}
open Heat.Helmholtz.Fiber.Envelope

lemma Patch.law_exists (h : Patch B b) (hu : Snapshot.System B I r b u) (hx : x ∈ B) :
    ∃ C D : Labels → ℝ, GermLaw b C D x := by
  obtain ⟨F,G,hf,hg,hn,he⟩ := h.test hu hx
  have ht := step_analytic hf e₂
  have hd := step_analytic hf e₁
  have hl := analytic_scalar (z := pair r b x) 0 (h.analytic _ (mem_image_of_mem r hx))
  refine ⟨fun q => -step e₂ (step e₂ F) q / step e₂ F q,
    fun q => (G q - step e₁ (step e₁ F) q - (1/q 0)*step e₁ F q) / step e₂ F q,
    (step_analytic ht e₂).neg.div ht hn,
    ((hg.sub (step_analytic hd e₁)).sub (hl.mul hd)).div ht hn,?_⟩
  have hc := pair_continuous (h.first _ hx).continuousAt (h.second _ hx).continuousAt
  filter_upwards [h.dom.eventually_mem hx,hc.eventually hf.eventually_analyticAt,
    hc.eventually (ht.continuousAt.eventually_ne hn),he] with y hy ha hv hh
  change laplacian (F ∘ pair r b) y = G (pair r b y) at hh
  rw [← hh,h.evaluate hy ha]
  change laplacian b y = (_ - _ - (1/r y)*_) / _ + _ * _
  field_simp
  ring

def FlatLaw (B : Set Point) (b : Scalar) :=
  ∀ x ∈ B, ∀ C D : Labels → ℝ, GermLaw b C D x → step e₁ C (pair r b x) = 0

end Circular
end Transnormal
end Heat.Flows
