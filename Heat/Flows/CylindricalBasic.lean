module

public import Heat.Flows.CylindricalAffine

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

/-- Although neither the joint labels nor their fibres need be simply
connected, the radial-constant coefficient descends to the transverse interval. -/
lemma FlatLaw.basic (hs : FlatLaw B b) (h : Patch B b) (hu : Snapshot.System B I r b u) :
    ∃ c : ℝ → ℝ, AnalyticOnNhd ℝ c (b '' B) ∧
      ∀ x ∈ B, ∀ C D : Labels → ℝ, GermLaw b C D x → C (pair r b x) = c (b x) := by
  choose! P Q hm using fun y hy => h.law_exists hu (x := y) hy
  let g (y : Point) := P y (pair r b y)
  have hl (y) (hy : y ∈ B) : LocalProfile b g y := by
    have hw := (h.dom.eventually_mem hy).and ((hm _ hy).near h hy)
    obtain ⟨H,hH,he⟩ := h.normal_label hy (hm _ hy).coeff
      (hw.mono fun z hz => hs z hz.1 _ _ hz.2)
    refine ⟨H,hH,?_⟩
    filter_upwards [hw,he] with z hz hv
    exact ((hm z hz.1).unique hz.2 h hz.1).1.trans hv
  obtain ⟨c,hc,hv⟩ := Heat.Helmholtz.Fiber.Envelope.glue h.dom hu.conn
    (fun _ => h.openLabel) hl
  exact ⟨c,hc,fun y hy _ _ hg => (hg.unique (hm _ hy) h hy).1.trans (hv _ hy)⟩

end Circular
end Transnormal
end Heat.Flows
