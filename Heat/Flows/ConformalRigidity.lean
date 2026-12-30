module

public import Heat.Flows.ConformalConstant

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


namespace Translation
variable {l m n z : ℝ → ℝ} {k d μ α β γ δ : ℝ} {v w : Coeff 4}

namespace Conformal
open Heat.Weighted
variable {ζ j j' : ℂ → ℂ} {D : ℂ} {c : Point} {ρ : ℝ}

namespace Branch
variable (h : Branch B d k D ζ) (hx : x ∈ B)
include h hx

lemma independent : regular (level ζ) (label D k ζ) x := by
  have hz : gradient (level ζ) x 2 = 1 := by
    rw [h.level_grad hx,real_grad (h.analytic _ hx),z_grad]
    simp
  have hn : gradient (level ζ) x ≠ 0 := by
    intro he
    rw [he,Pi.zero_apply] at hz
    exact zero_ne_one hz
  intro he
  obtain ⟨v,hv⟩ := Heat.Helmholtz.parallel he hn
  have hw := congrFun hv 2
  rw [Pi.smul_apply,hz,smul_eq_mul,mul_one,label,real_grad (h.symbol_analytic hx)] at hw
  have h₀ : (0:ℝ) = v := hw
  have hg := real_norm (h.symbol_analytic hx)
  change gradient (label D k ζ) x ⬝ᵥ gradient (label D k ζ) x = _ at hg
  rw [hv,← h₀,zero_smul,zero_dotProduct] at hg
  exact (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (h.symbol_regular hx))).ne hg

lemma gram_eq :
    gram (level ζ) (label D k ζ) x =
      thirdMetric d k (pair (level ζ) (label D k ζ) x) +
      (gradient (label D k ζ) x ⬝ᵥ gradient (label D k ζ) x) • Split.last := by
  rw [gram,h.level_norm hx,h.level_label hx]
  funext i
  fin_cases i <;> simp [thirdMetric,Split.last,pair]

lemma drift_eq : drift (level ζ) (label D k ζ) x = 0 := by
  rw [drift,pair,h.level_lap hx,h.label_lap hx]
  funext i
  fin_cases i <;> rfl

lemma recover {s : Set Point} (hs : s ⊆ fibre (level ζ) (label D k ζ) B x)
    (hc : IsPreconnected s) (hm : x ∈ s)
    (hg : ∀ y ∈ s, gram (level ζ) (label D k ζ) y = gram (level ζ) (label D k ζ) x) :
    ∀ y ∈ s, y = x := by
  let f := fun y => symbol D k (ζ (plane y))
  have ha : ContinuousOn f s := fun y hy =>
    ((h.symbol_analytic (hs hy).1).continuousAt.comp
      (analytic_plane y).continuousAt).continuousWithinAt
  have hn (y) (hy : y ∈ s) : ‖f y‖^2 = ‖f x‖^2 := by
    have hh := congrFun (hg y hy) 2
    change gradient (label D k ζ) y ⬝ᵥ gradient (label D k ζ) y =
      gradient (label D k ζ) x ⬝ᵥ gradient (label D k ζ) x at hh
    have hk := h.frequency
    have hd := h.scale
    rw [h.label_norm (hs hy).1,h.label_norm hx,(hs hy).2.2,mul_left_inj' (by positivity),
      mul_right_inj' (pow_ne_zero _ hk)] at hh
    exact hh
  have hp := constant_imag hc hm f ha (fun _ hy => (hs hy).2.2) hn
  intro y hy
  have he := constant_plane hc hm (h.symbol_analytic hx) (h.symbol_regular hx) hp y hy
  have hz := (hs hy).2.1
  rw [level,level,real_eq,real_eq,he,add_left_inj] at hz
  refine three_coords ?_ ?_ hz
  · rw [← plane_re y,he,plane_re]
  rw [← plane_im y,he,plane_im]

end Branch

end Conformal
end Translation
end Transnormal
end Heat.Flows
