module

public import Heat.Flows.ObliqueParameters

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

/-- Reduction of the nonseparable drift case using actual heat snapshots.
No polynomial ansatz or time separation is required. -/
theorem Drift.reduction (h : Drift B b C D) (hg : Polar.Branch B θ)
    (hu : Snapshot.System B I r b u) (hx : x ∈ B) (hd : step e₁ C (pair r b x) ≠ 0) :
    ∃ (U : Set Point) (H : ℝ → ℝ) (α : ℝ), U ⊆ B ∧ IsConnected U ∧ 0 < α ∧
      AnalyticOnNhd ℝ H (b '' U) ∧ (∀ s ∈ b '' U, 0 < deriv H s) ∧
      Model U (H ∘ b) α 1 0 := by
  obtain ⟨V,H,N,hv,hc,ha,hn,hr⟩ := h.normalize hx hd
  have hg' := branch_subset hg hr.dom hv
  have hu' := system_label (patch h.toPatch hr.dom hv)
    (system_subset hu hr.dom hc.isPreconnected hv) ha hn
  obtain ⟨x₀,h₀⟩ := hc.nonempty
  obtain ⟨U,hs,ht,hw⟩ := hr.active hg' h₀
  have hg'' := branch_subset hg' hw.dom hs
  obtain ⟨α,hp,hm⟩ := hw.parameters hg'' (system_subset hu' hw.dom ht.isPreconnected hs) ht
  refine ⟨U,N.shift ∘ H,α,hs.trans hv,ht,hp,?_,?_,hm⟩
  · rintro _ ⟨y,hy,rfl⟩
    have hj : AnalyticAt ℝ N.shift (H (b y)) := (hw.ode hg'' hy).shift_analytic
    exact hj.comp (ha _ (mem_image_of_mem b (hs hy)))
  rintro _ ⟨y,hy,rfl⟩
  have hi : HasDerivAt N.shift 1 (H (b y)) := (hw.ode hg'' hy).shift_deriv
  rw [(hi.comp _ (ha _ (mem_image_of_mem b (hs hy))).differentiableAt.hasDerivAt).deriv,
    one_mul]
  exact hn _ (mem_image_of_mem b (hs hy))

end Oblique
end Circular
end Transnormal
end Heat.Flows
