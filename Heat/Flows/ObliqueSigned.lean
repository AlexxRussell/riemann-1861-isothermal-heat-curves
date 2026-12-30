module

public import Heat.Flows.ObliqueUnit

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

variable {R : Placement} {o : Point}
open Heat.Helmholtz.Fiber.Envelope

def sectionS (H : ℝ → ℝ) (s : ℝ) := 1 / √(1 + H s ^ 2)

lemma sectionS_analytic (hh : AnalyticAt ℝ H s) : AnalyticAt ℝ (sectionS H) s := by
  have ha : AnalyticAt ℝ (fun t => 1 + H t ^ 2) s := analyticAt_const.add (hh.pow 2)
  have hn : 0 < 1 + H s ^ 2 := by positivity
  exact analyticAt_const.div (ha.contDiffAt.sqrt hn.ne').analyticAt (Real.sqrt_pos.mpr hn).ne'

lemma sign_choice {f : Scalar} (hf : ContinuousAt f x) (hn : f x ≠ 0) :
    ∃ ε : ℝ, ∀ᶠ y in 𝓝 x, f y = ε * |f y| ∧ f y ≠ 0 := by
  rcases lt_or_gt_of_ne hn with h|h
  · refine ⟨-1,?_⟩
    filter_upwards [hf.eventually (gt_mem_nhds h)] with y hy
    exact ⟨by simp [abs_of_neg hy],ne_of_lt hy⟩
  refine ⟨1,?_⟩
  filter_upwards [hf.eventually (lt_mem_nhds h)] with y hy
  exact ⟨by simp [abs_of_pos hy],ne_of_gt hy⟩

lemma signed_direction {ε : ℝ} (he : H (b x) * R.lat x = R.rise x)
    (hh : R.lat x = ε * |R.lat x|) (hn : R.lat x ≠ 0) :
    R.sine x = ε * sectionS H (b x) ∧ R.cosine x = H (b x) * (ε * sectionS H (b x)) := by
  have hs : R.size x = |R.lat x| * √(1 + H (b x) ^ 2) := by
    rw [Placement.size,← he,show R.lat x ^ 2 + (H (b x) * R.lat x)^2 =
      R.lat x ^ 2 * (1+H (b x) ^ 2) by ring,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]
  have ha : R.sine x = ε * sectionS H (b x) := by
    rw [Placement.sine,hs,sectionS,div_mul_eq_div_div]
    rw [show R.lat x / |R.lat x| = ε from (div_eq_iff (abs_ne_zero.mpr hn)).mpr hh]
    ring
  exact ⟨ha,by rw [← ha,Placement.sine,Placement.cosine,← he,mul_div_assoc]⟩

end Oblique
end Circular
end Transnormal
end Heat.Flows
