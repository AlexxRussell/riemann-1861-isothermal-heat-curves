module

public import Heat.Flows.ObliqueOscillator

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

lemma Model.profile_normal (h : Model B b α 1 0) (hg : Polar.Branch B θ) (hx : x ∈ B) :
    ∃ F : Labels → ℝ, Normal α F (pair θ z₀ x) ∧ b =ᶠ[𝓝 x] F ∘ pair θ z₀ := by
  obtain ⟨F,hf,he⟩ := h.local_chart hg hx
  have hy := h.height _ hx
  rw [vertical_eq hg hx hf.analytic he] at hy
  have hb := h.label _ hx
  rw [show b x = F (pair θ z₀ x) from he.self_of_nhds] at hb
  exact ⟨F,⟨hf,h.scale,hb,fun hh => hy (by simp [hh])⟩,he⟩

def horizontal (a d : ℝ) (x : Point) := a*x 0 + d*x 1
def level (a d : ℝ) (x : Point) := horizontal a d x / r x
def altitude (t : ℝ) (x : Point) := x 2 + t

lemma Model.local_shape (h : Model B b α 1 0) (hg : Polar.Branch B θ) (hx : x ∈ B) :
    ∃ a d t : ℝ, level a d x ≠ 0 ∧
      ∀ᶠ y in 𝓝 x, b y * level a d y = altitude t y := by
  obtain ⟨F,hf,he⟩ := h.profile_normal hg hx
  obtain ⟨a,d,ha⟩ := hf.harmonic
  obtain ⟨t,ht⟩ := hf.displacement_constant
  have hc := pair_continuous (hg.ana _ hx).continuousAt (z_analytic x).continuousAt
  have hw (y) (hy : y ∈ B) : level a d y = a*cos (θ y) + d*sin (θ y) := by
    rw [level,horizontal,← hg.x _ hy,← hg.y _ hy,div_eq_iff (h.positive _ hy).ne']
    ring
  refine ⟨a,d,t,?_,?_⟩
  · have hn := hf.inverse
    rw [ha.self_of_nhds] at hn
    rw [hw _ hx]
    intro hz
    apply (zero_ne_one : (0 : ℝ) ≠ 1)
    simpa only [pair,cons_val,hz,mul_zero] using hn
  filter_upwards [h.dom.eventually_mem hx,he,hc.eventually ha,hc.eventually ht]
    with y hy hv hh hk
  rw [hw _ hy,hv]
  rw [hh] at hk
  exact hk

end Oblique
end Circular
end Transnormal
end Heat.Flows
