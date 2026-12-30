module

public import Heat.Weighted.Gaussian

@[expose] public section

/-! After one exponential has been removed, equality of two Gaussian
traces still determines H and s². Eliminating their logarithmic derivatives
would otherwise force a nonzero quartic to vanish on an interval. -/

noncomputable section
namespace Heat.Weighted
open Flows Real Matrix Set Filter
open scoped Topology


variable {x y : Point} {I : Set ℝ} {μ t a b v : ℝ}

def residual (μ a t : ℝ) := a - 4*t - 8*μ*t^2
def residualD (μ t : ℝ) := -4 - 16*μ*t

lemma residual_derivative (μ a t : ℝ) :
    HasDerivAt (residual μ a) (residualD μ t) t := by
  unfold residual residualD
  compute_derivative

lemma residual_not_zero (h : ∀ᶠ t in 𝓝 v, residual μ a t = 0) : False := by
  have h' := deriv_zero_near (residual_derivative μ a) h
  have h'' := deriv_zero_near (g := fun _ => -16*μ)
    (fun t => by unfold residualD; compute_derivative) h'
  have h₀ : μ = 0 := by linarith only [h''.self_of_nhds]
  have hd := h'.self_of_nhds
  norm_num [residualD,h₀] at hd

lemma residual_product_nonzero (h : ∀ᶠ t in 𝓝 v,
    residual μ a t * residual μ b t - 8*t^2 * residualD μ t = 0) : False := by
  have hpoly : ∀ᶠ t in 𝓝 v, (64*μ^2)*t^4 + (192*μ)*t^3 +
      (48-8*μ*(a+b))*t^2 + (-4*(a+b))*t + a*b = 0 := by
    filter_upwards [h] with t ht
    unfold residual residualD at ht
    linear_combination ht
  have h₀ : μ = 0 := by
    have h₁ := quartic_leading hpoly
    nlinarith only [h₁]
  subst μ
  have h₁ : ∀ᶠ t in 𝓝 v, 48*t^2 + (-4*(a+b))*t + a*b = 0 := by
    filter_upwards [hpoly] with t ht
    simpa using ht
  have h₂ := deriv_zero_near (g := fun t => 96*t-4*(a+b)) (fun _ => by compute_derivative) h₁
  have h₃ := deriv_zero_near (g := fun _ => 96) (fun _ => by compute_derivative) h₂
  exact (by norm_num : (96:ℝ) ≠ 0) h₃.self_of_nhds

lemma pulse_law (ho : IsOpen I) (hi : I ⊆ Ioi (0:ℝ))
    (h : ∀ t ∈ I, pulse t x - pulse t y = a * exp (μ*t)) :
    ∀ t ∈ I, residual μ (s x^2) t * pulse t x =
      residual μ (s y^2) t * pulse t y := by
  intro t ht
  have hp : 0 < t := hi ht
  have h₁ := (pulse_time hp x).fun_sub (pulse_time hp y)
  have h₂ : HasDerivAt (fun τ => a * exp (μ*τ)) (μ*(a*exp (μ*t))) t := by
    compute_derivative
  have he := h₁.unique (h₂.congr_of_eventuallyEq (Filter.eventually_of_mem (ho.mem_nhds ht) h))
  rw [← h t ht] at he
  unfold residual
  field_simp at he
  linear_combination he

lemma pulse_log_derivative (ht : 0 < t) (x : Point) (μ : ℝ) :
    HasDerivAt (fun τ => residual μ (s x^2) τ * pulse τ x)
      ((residualD μ t + residual μ (s x^2) t * ((s x^2-4*t)/(8*t^2))) * pulse t x) t := by
  exact ((residual_derivative _ _ _).fun_mul (pulse_time ht x)).congr_deriv (by ring)

lemma law_eliminate {u w : ℝ} (ht : 0 < t) (hu : 0 < u)
    (h : residual μ a t * u = residual μ b t * w)
    (hd : (residualD μ t + residual μ a t * ((a-4*t)/(8*t^2))) * u =
          (residualD μ t + residual μ b t * ((b-4*t)/(8*t^2))) * w) :
    (a-b) * (residual μ a t * residual μ b t - 8*t^2 * residualD μ t) = 0 := by
  have h' : (8*t^2*residualD μ t + residual μ a t * (a-4*t)) * u =
            (8*t^2*residualD μ t + residual μ b t * (b-4*t)) * w := by
    field_simp at hd
    linear_combination hd
  have e : residual μ a t - residual μ b t = a-b := by unfold residual;ring
  apply mul_right_cancel₀ hu.ne'
  linear_combination residual μ b t * h' -
    (8*t^2*residualD μ t + residual μ b t*(b-4*t)) * h + 8*t^2*residualD μ t*u * e

theorem pulse_recovers (ho : IsOpen I) (hn : I.Nonempty) (hi : I ⊆ Ioi (0:ℝ))
    (hx : x ∈ upper) (h : ∀ t ∈ I, pulse t x - pulse t y = a * exp (μ*t)) :
    H x = H y ∧ s x^2 = s y^2 := by
  obtain ⟨v,hv⟩ := hn
  have h₁ := pulse_law ho hi h
  have hs : s x^2 = s y^2 := by
    by_contra hne
    apply residual_product_nonzero (μ := μ) (a := s x^2) (b := s y^2) (v := v)
    filter_upwards [ho.mem_nhds hv] with t ht
    have hp : 0 < t := hi ht
    have hd := (pulse_log_derivative hp x μ).unique
      ((pulse_log_derivative hp y μ).congr_of_eventuallyEq
        (Filter.eventually_of_mem (ho.mem_nhds ht) h₁))
    exact (mul_eq_zero.mp (law_eliminate hp (pulse_pos hp hx) (h₁ t ht) hd)).resolve_left
      (sub_ne_zero.mpr hne)
  refine ⟨?_,hs⟩
  by_contra hn
  apply residual_not_zero (μ := μ) (a := s y^2) (v := v)
  filter_upwards [ho.mem_nhds hv] with t ht
  have he := h₁ t ht
  simp only [pulse,heat,add_zero,gaussian,hs] at he
  by_contra hn'
  exact hn (mul_right_cancel₀ (gaussian_pos (hi ht) (s y)).ne' (mul_left_cancel₀ hn' he))

end Heat.Weighted
