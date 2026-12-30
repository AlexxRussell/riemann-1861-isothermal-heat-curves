module

public import Heat.Flows.ObliqueCoefficients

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

lemma Region.circle_not_fixed (h : Region B b N) (hx : x ∈ B)
    (he : ∀ᶠ y in 𝓝 x, circle b y = c (b y)) : False := by
  apply h.variation hx
  filter_upwards [h.dom.mem_nhds hx,he] with y hy hh _ hb
  rw [(h.laws _ hy).2.1,hb] at hh
  have hh' := he.self_of_nhds
  rw [(h.laws _ hx).2.1] at hh'
  exact mul_left_cancel₀ (h.mix _ hx) (add_right_cancel (hh.trans hh'.symm))

lemma Region.angle_active (h : Region B b N) (hg : Polar.Branch B θ) (hx : x ∈ B)
    (hf : Local N F (pair θ z₀ x)) (he : b =ᶠ[𝓝 x] F ∘ pair θ z₀)
    (hz : step e₁ F =ᶠ[𝓝 (pair θ z₀ x)] 0) : False := by
  have hc := pair_continuous (hg.ana _ hx).continuousAt (z_analytic x).continuousAt
  apply h.circle_not_fixed hx (c := fun _ => 0)
  filter_upwards [h.dom.mem_nhds hx,hc.eventually hf.analytic.eventually_analyticAt,
    hc.eventually (eventually_eventually_nhds.mpr hz),eventually_eventually_nhds.mpr he]
    with y hy ha hb hh
  rw [angular_law hg hy ha hh,step_eq _ hb]
  simp [step]

lemma Region.leading (h : Region B b N) (hg : Polar.Branch B θ) (hx : x ∈ B) :
    ∃ y ∈ B, N.p (b y) ≠ 0 := by
  by_contra! hn
  have hh (y) (hy : y ∈ B) : N.t (b y) = 0 := by
    have he : N.p =ᶠ[𝓝 (b y)] 0 :=
      (h.openLabel hy).recover (fun t => N.p t = 0) ((h.dom.eventually_mem hy).mono hn)
    have hc := (h.coefficients hg hy).2.1
    simp [Relations.a₁,hn _ hy,he.deriv_eq] at hc
    exact hc.resolve_left (h.mix _ hy)
  obtain ⟨F,hf,he⟩ := h.local_chart hg hx
  apply h.angle_active hg hx hf he
  have hc := pair_continuous (hg.ana _ hx).continuousAt (z_analytic x).continuousAt
  apply recover_identity (P := fun q => step e₁ F q = 0) (hg.ana _ hx)
    (z_analytic x) (regular_angle hg hx)
  filter_upwards [h.dom.mem_nhds hx,hc.eventually hf.analytic.eventually_analyticAt,
    eventually_eventually_nhds.mpr he] with y hy ha hb
  apply sq_eq_zero_iff.mp
  rw [← angular_eq hg hy ha hb,(h.laws _ hy).1,hn _ hy,hh _ hy,zero_mul,zero_add]

end Oblique
end Circular
end Transnormal
end Heat.Flows
