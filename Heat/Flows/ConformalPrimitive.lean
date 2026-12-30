module

public import Heat.Flows.ConformalBranch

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

lemma primitives (d k : ℝ) (D w u : ℂ) :
    ∃ F : ℂ → ℂ, F w = u ∧ ∀ z, HasDerivAt F (primitiveSlope d k D z) z := by
  have hd : Differentiable ℂ (primitiveSlope d k D) := by
    unfold primitiveSlope symbol
    fun_prop
  obtain ⟨F,hf,hg⟩ := hd.isExactOn_univ.with_val_at w u
  exact ⟨F,hf,fun z => hg _ (mem_univ z)⟩

/-- For any admissible scale, frequency, amplitude and marked inverse value
there is a ball about the prescribed point carrying the third family. -/
theorem exists_inverse (hd : 0 < d) (hk : k ≠ 0) (hD : D ≠ 0) (w : ℂ) (x : Point) :
    ∃ (r : ℝ) (F ζ : ℂ → ℂ), 0 < r ∧ ζ (plane x) = w ∧ Inverse (ball x r) d k D F ζ := by
  obtain ⟨F,hf,hg⟩ := primitives d k D w (plane x)
  have ha : Differentiable ℂ F := fun z => (hg z).differentiableAt
  have hn : deriv F w ≠ 0 := by rw [(hg w).deriv]; exact primitive_nonzero hd _ _ _
  let ζ := (ha.analyticAt w).hasStrictDerivAt.localInverse _ _ _ hn
  have hz : AnalyticAt ℂ ζ (plane x) := by
    rw [← hf]
    exact (ha.analyticAt w).analyticAt_localInverse hn
  have hm : ζ (plane x) = w := by
    rw [← hf]
    exact ((ha.analyticAt w).hasStrictDerivAt.eventually_left_inverse hn).self_of_nhds
  have hr : ∀ᶠ u in 𝓝 (plane x), F (ζ u) = u := by
    rw [← hf]
    exact (ha.analyticAt w).hasStrictDerivAt.eventually_right_inverse hn
  obtain ⟨r,hr',hh⟩ := Sharp.local_ball ((analytic_plane x).continuousAt.eventually
    (hz.eventually_analyticAt.and (eventually_eventually_nhds.mpr hr)))
  exact ⟨r,F,ζ,hr',hm,open_ball _ _,hd,hk,hD,hg,fun _ hy => (hh _ hy).1,fun _ hy => (hh _ hy).2⟩

lemma real_norm (ha : AnalyticAt ℂ j (plane x)) :
    gradient (realOf j) x ⬝ᵥ gradient (realOf j) x = ‖deriv j (plane x)‖^2 := by
  rw [real_grad ha,dot₃,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp only [cons_val]
  ring

lemma real_Z (ha : AnalyticAt ℂ j (plane x)) :
    gradient (realOf j) x ⬝ᵥ gradient Z x = 0 := by
  rw [real_grad ha,z_grad]
  simp

lemma real_weight (ha : AnalyticAt ℂ j (plane x)) (hb : AnalyticAt ℂ j' (plane x))
    {u : ℂ} (he : deriv j' (plane x) = u * deriv j (plane x)) :
    gradient (realOf j) x ⬝ᵥ gradient (realOf j') x = u.re * ‖deriv j (plane x)‖^2 := by
  rw [real_grad ha,real_grad hb,dot₃,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,he]
  simp only [cons_val,Complex.mul_re,Complex.mul_im]
  ring

end Conformal
end Translation
end Transnormal
end Heat.Flows
