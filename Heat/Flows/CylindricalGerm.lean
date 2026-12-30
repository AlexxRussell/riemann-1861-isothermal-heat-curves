module

public import Heat.Flows.ObliqueTime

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

/-- A local affine law for the Laplacian of an orthogonal transverse label. -/
structure GermLaw (b : Scalar) (C D : Labels → ℝ) (x : Point) : Prop where
  coeff : AnalyticAt ℝ C (pair r b x)
  offset : AnalyticAt ℝ D (pair r b x)
  law : ∀ᶠ y in 𝓝 x, laplacian b y = D (pair r b y) + C (pair r b y) * width b y

lemma GermLaw.near (hg : GermLaw b C D x) (h : Patch B b) (hx : x ∈ B) :
    ∀ᶠ y in 𝓝 x, GermLaw b C D y := by
  have hc := pair_continuous (h.first _ hx).continuousAt (h.second _ hx).continuousAt
  filter_upwards [hc.eventually hg.coeff.eventually_analyticAt,
    hc.eventually hg.offset.eventually_analyticAt,eventually_eventually_nhds.mpr hg.law]
    with y h₁ h₂ h₃
  exact ⟨h₁,h₂,h₃⟩

lemma GermLaw.unique (hg : GermLaw b C D x) (hh : GermLaw b P Q x)
    (h : Patch B b) (hx : x ∈ B) :
    C (pair r b x) = P (pair r b x) ∧ D (pair r b x) = Q (pair r b x) := by
  have he : ∀ᶠ y in 𝓝 x, r y = r x → b y = b x →
      (C (pair r b x)-P (pair r b x)) * width b y + D (pair r b x) = Q (pair r b x) := by
    filter_upwards [hg.law,hh.law] with y hy hz hr hb
    rw [pair_eq_iff.mpr ⟨hr,hb⟩] at hy hz
    linear_combination hz - hy
  obtain ⟨hc,hd⟩ := h.compare hx he
  exact ⟨sub_eq_zero.mp hc,hd⟩

lemma GermLaw.restrict (hg : GermLaw b C D x) (h : Patch B b) (hx : x ∈ B) :
    ∃ U ⊆ B, IsPreconnected U ∧ x ∈ U ∧ Oblique.Drift U b C D := by
  obtain ⟨U,ho,hc,h₀,hs⟩ := neighborhood_ball ((h.dom.eventually_mem hx).and (hg.near h hx))
  have hu : U ⊆ B := fun _ hy => (hs _ hy).1
  refine ⟨U,hu,hc,h₀,Oblique.patch h ho hu,?_,?_,fun _ hy => (hs _ hy).2.law.self_of_nhds⟩
  · rintro _ ⟨y,hy,rfl⟩
    exact (hs y hy).2.coeff
  rintro _ ⟨y,hy,rfl⟩
  exact (hs y hy).2.offset

end Circular
end Transnormal
end Heat.Flows
