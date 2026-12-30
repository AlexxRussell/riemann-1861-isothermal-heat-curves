module

public import Heat.Weighted.Thermal
public import Heat.Weighted.Vertical
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM

@[expose] public section

/-! For any basic snapshot with basic Laplacian, the radial direction
lies in the kernel of its label Hessian. Consequently Euler's identity
holds locally, up to one additive constant. -/

noncomputable section
namespace Heat.Weighted
open Flows Real Matrix Set Filter
open scoped Topology


variable {B : Set Point} {p : Point} {u : Scalar} {F : Labels → ℝ} {q : Labels}

lemma lap_chart (hp : p ∈ upper) (hf : ContDiffAt ℝ 2 F (pair H Q p))
    (he : u =ᶠ[𝓝 p] F ∘ pair H Q) :
    laplacian u p = normal F (pair H Q p) ⬝ᵥ gram H Q p := by
  rw [lap_congr he,lap_chain (smooth_H hp) (smooth_Q hp) hf]
  have hd : drift H Q p = 0 := by
    funext i
    fin_cases i <;> simp [drift,pair,harmonic_H hp,harmonic_Q hp]
  rw [hd,map_zero,add_zero]

lemma normal_chart (ho : IsOpen B) (hB : B ⊆ upper) (hp : p ∈ B)
    (hf : ContDiffAt ℝ 2 F (pair H Q p)) (he : u =ᶠ[𝓝 p] F ∘ pair H Q)
    (hb : basicOnArcs H Q B (laplacian u)) :
    normal F (pair H Q p) ⬝ᵥ d p = 0 ∧ normal F (pair H Q p) ⬝ᵥ e p = 0 := by
  have hu := hB hp
  obtain ⟨γ,hγ,hγ',hmem⟩ := local_parameter ho hp (smooth_H hu) (smooth_Q hu) (smooth_r hu)
    (radius_det_Q hu)
  have ht : Tendsto γ (𝓝 (r p)) (𝓝 p) := by
    simpa only [hγ] using hγ'.continuousAt.tendsto
  let v := normal F (pair H Q p)
  have hz : ∀ᶠ t in 𝓝 (r p), 1/(2*t^3)*(v ⬝ᵥ d p) + 1/(2*t)*(v ⬝ᵥ e p) +
      (v ⬝ᵥ k p - laplacian u p) = 0 := by
    filter_upwards [hmem,ht.eventually (eventually_eventually_nhds.mpr he)] with t hm he'
    have hm' := connectedComponentIn_subset _ _ hm.1
    have hq := pair_eq_iff.mpr hm'.2
    have hl := lap_chart (hB hm'.1) (F := F) (u := u) (by rwa [hq]) he'
    rw [hq,along_fibre hB hp hm',hm.2] at hl
    have hh := hb _ hp _ hm.1 _ (mem_connectedComponentIn (self_mem_fibre hp H Q))
    unfold v
    linear_combination hh - hl
  obtain ⟨h₁,h₂,_⟩ := reciprocal_unique (r_pos hu) hz
  exact ⟨h₁,h₂⟩

theorem radial_hess (ho : IsOpen B) (hB : B ⊆ upper) (hp : p ∈ B)
    (hf : ContDiffAt ℝ 2 F (pair H Q p)) (he : u =ᶠ[𝓝 p] F ∘ pair H Q)
    (hb : basicOnArcs H Q B (laplacian u)) :
    (Hess F (pair H Q p)).flip (pair H Q p) = 0 := by
  obtain ⟨hd,he'⟩ := normal_chart ho hB hp hf he hb
  let q := pair H Q p
  have hsym : Hess F q e₁ e₂ = Hess F q e₂ e₁ :=
    (hf.isSymmSndFDerivAt (by simp)).eq e₁ e₂
  change normal F q ⬝ᵥ d p = 0 at hd
  change normal F q ⬝ᵥ e p = 0 at he'
  rw [dot₃] at hd he'
  simp only [normal,d,e,Matrix.cons_val,hsym] at hd he'
  have h₂ : Hess F q e₂ e₁ + s p * Hess F q e₂ e₂ = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (H_pos (hB hp)).ne')
    linear_combination -he' / 2
  have h₁ : Hess F q e₁ e₁ + s p * Hess F q e₁ e₂ = 0 := by
    rw [hsym]
    linear_combination hd - s p * h₂
  have hq : q = H p • e₁ + Q p • e₂ := labels_decomp q
  have hz (w : Labels) : Hess F q w q =
      H p * (Hess F q w e₁ + s p * Hess F q w e₂) := by
    calc
      _ = Hess F q w (H p • e₁ + Q p • e₂) := congrArg (Hess F q w) hq
      _ = _ := by rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,Q]; ring
  apply ContinuousLinearMap.ext
  intro w
  change (Hess F q).flip q w = 0
  rw [labels_decomp w,map_add,map_smul,map_smul,ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.flip_apply,hz,hz,h₁,h₂]
  simp

def intercept (F : Labels → ℝ) (q : Labels) := F q - fderiv ℝ F q q

lemma intercept_derivative (hf : ContDiffAt ℝ 2 F q)
    (hz : (Hess F q).flip q = 0) : HasFDerivAt (𝕜 := ℝ) (intercept F) 0 q := by
  have h₁ := hf.differentiableAt (by decide)
  have h₂ := (show ContDiffAt ℝ 1 (fderiv ℝ F) q from
    hf.fderiv_right (by norm_num)).differentiableAt (by decide)
  have hh := h₁.hasFDerivAt.sub
    (h₂.hasFDerivAt.clm_apply (hasFDerivAt_id (𝕜 := ℝ) q))
  unfold Hess at hz
  simp only [Pi.sub_def,id_eq,hz,add_zero,ContinuousLinearMap.comp_id,sub_self] at hh
  exact hh

lemma intercept_constant (hf : ContDiffAt ℝ 2 F q)
    (hz : ∀ᶠ t in 𝓝 q, (Hess F t).flip t = 0) :
    ∀ᶠ t in 𝓝 q, intercept F t = intercept F q := by
  have he : ∀ᶠ t in 𝓝 q, HasFDerivAt (𝕜 := ℝ) (intercept F) 0 t := by
    filter_upwards [hf.eventually (by decide),hz] with t ht he
    exact intercept_derivative ht he
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp he
  filter_upwards [Metric.ball_mem_nhds q hε] with t ht
  exact Metric.isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball q ε).isPreconnected
    (fun _ h => (hball h).differentiableAt.differentiableWithinAt)
    (fun _ h => (hball h).fderiv) ht (Metric.mem_ball_self hε)

theorem euler_chart (ho : IsOpen B) (hB : B ⊆ upper) (hp : p ∈ B)
    (hf : ContDiffAt ℝ 2 F (pair H Q p)) (he : u =ᶠ[𝓝 p] F ∘ pair H Q)
    (hb : basicOnArcs H Q B (laplacian u)) :
    ∀ᶠ q in 𝓝 (pair H Q p), intercept F q = intercept F (pair H Q p) := by
  obtain ⟨σ,hσ,hs,hq,_⟩ := arc_section ho hp (smooth_H (hB hp))
    (smooth_Q (hB hp)) (regular_HQ (hB hp))
  have ht : Tendsto σ (𝓝 (pair H Q p)) (𝓝 p) := by
    simpa only [hσ] using hs.continuousAt.tendsto
  apply intercept_constant hf
  filter_upwards [hq,hf.eventually (by decide),ht (ho.mem_nhds hp),
    ht.eventually (eventually_eventually_nhds.mpr he)] with q hq' hf' hp' he'
  have h := radial_hess (F := F) (u := u) ho hB hp' (by rwa [hq']) he' hb
  rwa [hq'] at h

end Heat.Weighted
