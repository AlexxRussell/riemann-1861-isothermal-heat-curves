module

public import Heat.Flows.CylindricalBasic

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

lemma FlatLaw.relabel (hs : FlatLaw B b) (h : Patch B b) (hu : Snapshot.System B I r b u)
    (hx : x ∈ B) : ∃ H : ℝ → ℝ, AnalyticOnNhd ℝ H (b '' B) ∧ StrictMonoOn H (b '' B) ∧
      (∀ s ∈ b '' B, 0 < deriv H s) ∧ Patch B (H ∘ b) ∧
      ∃ U ⊆ B, IsOpen U ∧ IsPreconnected U ∧ x ∈ U ∧ levels U (H ∘ b) := by
  obtain ⟨c,hc,he⟩ := hs.basic h hu
  obtain ⟨ho,hp⟩ := h.toFrame.range hu.conn
  obtain ⟨H,hH⟩ := gauge ho hp (mem_image_of_mem b hx) hc
  have hh := Oblique.system_label h hu hH.analytic hH.positive
  have hk : Patch B (H ∘ b) := ⟨(h.change hH.analytic hH.positive).1,h.positive⟩
  obtain ⟨C,D,hg⟩ := h.law_exists hu hx
  obtain ⟨U,hs',hu',hx',hj⟩ := hg.restrict h hx
  let L := Function.invFunOn H (b '' B)
  let V : Labels → ℝ := fun z => deriv H (L (z 1)) * D ![z 0,L (z 1)]
  refine ⟨H,hH.analytic,hH.strict,hH.positive,hk,U,hs',hj.dom,hu',hx',?_⟩
  apply (Oblique.patch hk hj.dom hs').levels (Oblique.system_subset hh hj.dom hu' hs') (D := V)
  intro y hy
  have hm := mem_image_of_mem b (hs' hy)
  have hi : L (H (b y)) = b y := hH.strict.injOn.leftInvOn_invFunOn hm
  have h₀ : GermLaw b C D y :=
    ⟨hj.speedAnalytic _ (mem_image_of_mem _ hy),hj.restAnalytic _ (mem_image_of_mem _ hy),
      (hj.dom.eventually_mem hy).mono hj.law⟩
  change laplacian (H ∘ b) y = deriv H (L (H (b y))) * D ![r y,L (H (b y))]
  rw [hi,lap_scalar (hj.second _ hy).contDiffAt (hH.analytic _ hm).contDiffAt,hj.law _ hy,
    he _ (hs' hy) C D h₀]
  unfold width pair
  linear_combination (gradient b y ⬝ᵥ gradient b y) * hH.equation _ hm

end Circular
end Transnormal
end Heat.Flows
