module

public import Heat.Flows.Mirror

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Cover

def angle (z : ℝ) : ℝ := z + sin (z/2) / 2
def rate (z : ℝ) : ℝ := 1 + cos (z/2) / 4
def J := Ioo (-1:ℝ) (2*π+1)

lemma angle_smooth : ContDiff ℝ 2 angle := by unfold angle; fun_prop
lemma angle_deriv (z : ℝ) : HasDerivAt angle (rate z) z := by
  unfold angle rate
  compute_derivative

lemma rate_pos (z : ℝ) : 0 < rate z := by
  unfold rate
  linarith [neg_one_le_cos (z/2)]

lemma angle_zero : angle 0 = 0 := by simp [angle]

lemma angle_period : angle (2*π) = 2*π := by
  simp [angle,show 2*π/2 = π by ring]

lemma rates : rate 0 = 5/4 ∧ rate (2*π) = 3/4 := by
  norm_num [rate,show 2*π/2 = π by ring]

lemma source : (0:ℝ) ∈ J := ⟨by norm_num, by linarith [pi_pos]⟩

lemma target : 2*π ∈ J := ⟨by linarith [pi_pos],by linarith⟩

theorem overlap :
    ∃ σ, Mirror.Overlap J σ (2*π) ∧ deriv σ 0 = 5/3 ∧
      ∀ᶠ z in 𝓝 (0:ℝ), angle (σ z) = angle z + 2*π := by
  let L : ℝ ≃L[ℝ] ℝ := .unitsEquivAut ℝ (.mk0 _ (rate_pos (2*π)).ne')
  have H : HasFDerivAt angle (L : ℝ →L[ℝ] ℝ) (2*π) := angle_deriv _
  have hc : ContDiffAt ℝ 2 angle (2*π) := angle_smooth.contDiffAt
  let f := hc.localInverse H (by decide)
  have hf : ContDiffAt ℝ 2 f (angle (2*π)) := hc.to_localInverse H (by decide)
  have hg : f (angle (2*π)) = 2*π := hc.localInverse_apply_image H (by decide)
  let F := fun z => angle z + 2*π
  have H₀ : F 0 = angle (2*π) := by simp [F,angle_zero,angle_period]
  have H₂ : ContDiff ℝ 2 F := angle_smooth.add contDiff_const
  have hf' : ContDiffAt ℝ 2 f (F 0) := by rwa [H₀]
  let σ := f ∘ F
  have hs : ContDiffAt ℝ 2 σ 0 := hf'.comp 0 H₂.contDiffAt
  have he : σ 0 = 2*π := by rw [show σ 0 = f (F 0) from rfl,H₀,hg]
  have hi : ∀ᶠ y in 𝓝 (angle (2*π)), angle (f y) = y :=
    (hc.hasStrictFDerivAt H (by decide)).eventually_right_inverse
  have hσ : ∀ᶠ x in 𝓝 (0:ℝ), angle (σ x) = F x :=
    H₂.continuous.continuousAt.eventually (by rwa [H₀])
  have hd := (hs.eventually (by decide)).mono fun _ hx => hx.differentiableAt (by decide)
  have h' : ∀ᶠ x in 𝓝 (0:ℝ), rate (σ x) * deriv σ x = rate x := by
    filter_upwards [hd,eventually_eventually_nhds.mpr hσ] with x hx h
    have h₁ : HasDerivAt (angle ∘ σ) (rate (σ x) * deriv σ x) x :=
      (angle_deriv _).comp x hx.hasDerivAt
    exact h₁.unique (((angle_deriv x).add_const (2*π)).congr_of_eventuallyEq h)
  have H' : deriv σ 0 = 5/3 := by
    have := h'.self_of_nhds
    rw [he,rates.1,rates.2] at this
    linarith
  refine ⟨σ,⟨source,target,he,hd,?_⟩,H',hσ⟩
  have hrate : Continuous rate := by unfold rate; fun_prop
  have hlt : ∀ᶠ x in 𝓝 (0:ℝ), rate (σ x) < rate x :=
    (hrate.continuousAt.comp hs.continuousAt).eventually_lt hrate.continuousAt
      (by rw [Function.comp_apply,he,rates.1,rates.2]; norm_num)
  filter_upwards [h',hlt] with x hx hlt'
  have hgt : 1 < deriv σ x := by
    apply lt_of_mul_lt_mul_left _ (rate_pos (σ x)).le
    rwa [mul_one,hx]
  nlinarith

end Cover
end Heat.Flows
