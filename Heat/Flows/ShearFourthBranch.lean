module

public import Heat.Flows.ShearContinueGlobal

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed

namespace Spatial
open Heat.Helmholtz FiniteHeat Transnormal Quadratic TranslationODE
open scoped ContDiff
variable {A : Labels → Point} {W V : Labels → Labels}
  {a b : ℝ → ℝ} {r s : Scalar} {p x : Point} {ρ ρ' k : ℝ} {F G : ℝ → ℝ}

lemma branch_of_relation (ho : IsOpen (ball p ρ)) (hc : IsPreconnected (ball p ρ))
    (hU : IsOpen (ball x ρ')) (hx : x ∈ ball x ρ') (hs : ball x ρ' ⊆ ball p ρ)
    (Θ θ : Scalar) (hΘ : AnalyticOnNhd ℝ Θ (ball p ρ))
    (he : EqOn Θ θ (ball x ρ')) (hθ : Polar.Branch (ball x ρ') θ) :
    Polar.Branch (ball p ρ) Θ := by
  let fsin : Scalar := fun y => y 0 * sin (Θ y) - y 1 * cos (Θ y)
  let fcos : Scalar := fun y => y 0 * cos (Θ y) + y 1 * sin (Θ y)
  have hfsin_ana : AnalyticOnNhd ℝ fsin (ball p ρ) := fun y hy =>
    ((show ContDiffAt ℝ ω (fun z : Point => z 0) y by fun_prop).analyticAt.mul
      ((hΘ y hy).contDiffAt (n := ω)).sin.analyticAt).sub
      ((show ContDiffAt ℝ ω (fun z : Point => z 1) y by fun_prop).analyticAt.mul
        ((hΘ y hy).contDiffAt (n := ω)).cos.analyticAt)
  have hfsin_zero : EqOn fsin (fun _ => 0) (ball p ρ) := by
    refine TranslationODE.Spatial.extend_real hc hx hU hs hfsin_ana
      (fun _ _ => analyticAt_const) ?_
    intro y hy
    change y 0 * sin (Θ y) - y 1 * cos (Θ y) = 0
    rw [he hy,← hθ.x y hy,← hθ.y y hy]
    ring
  have haway : ∀ y ∈ ball p ρ, 0 < Heat.Weighted.r y := by
    intro y hy
    by_contra hn
    have hr0 : Heat.Weighted.r y = 0 := le_antisymm (not_lt.mp hn) (sqrt_nonneg _)
    have hsq := Heat.Weighted.r_sq y
    rw [hr0] at hsq
    have hy0 : y 0 = 0 := by nlinarith [sq_nonneg (y 1)]
    have hy1 : y 1 = 0 := by nlinarith [sq_nonneg (y 0)]
    have hupd_mem (i : Fin 3) : ∀ᶠ t in 𝓝 (y i), Function.update y i t ∈ ball p ρ :=
      (hasDerivAt_update y i (y i)).continuousAt.eventually
        (by simpa [Function.update_eq_self] using ho.mem_nhds hy)
    have hΘd (i : Fin 3) : HasDerivAt (Θ ∘ Function.update y i)
        (deriv (Θ ∘ Function.update y i) (y i)) (y i) := by
      have hd := (hΘ y hy).differentiableAt
      rw [← Function.update_eq_self i y] at hd
      exact (hd.hasFDerivAt.comp_hasDerivAt (y i) (hasDerivAt_update y i (y i)))
        |>.differentiableAt.hasDerivAt
    have hd0 : HasDerivAt (fsin ∘ Function.update y 0) (sin (Θ y)) (y 0) := by
      have h0 : HasDerivAt (fun t : ℝ => t * sin (Θ (Function.update y 0 t)) -
          y 1 * cos (Θ (Function.update y 0 t))) (sin (Θ y)) (y 0) := by
        have ht := ((hasDerivAt_id' (y 0)).mul (hΘd 0).sin).sub
          ((hΘd 0).cos.const_mul (y 1))
        apply ht.congr_deriv
        simp [hy0,hy1]
        rw [← hy0,Function.update_eq_self]
      exact h0.congr_of_eventuallyEq (Eventually.of_forall fun t => by simp [fsin])
    have hd1 : HasDerivAt (fsin ∘ Function.update y 1) (-cos (Θ y)) (y 1) := by
      have h1 : HasDerivAt (fun t : ℝ => y 0 * sin (Θ (Function.update y 1 t)) -
          t * cos (Θ (Function.update y 1 t))) (-cos (Θ y)) (y 1) := by
        have ht := ((hΘd 1).sin.const_mul (y 0)).sub
          ((hasDerivAt_id' (y 1)).mul (hΘd 1).cos)
        apply ht.congr_deriv
        simp [hy0,hy1]
        rw [← hy1,Function.update_eq_self]
      exact h1.congr_of_eventuallyEq (Eventually.of_forall fun t => by simp [fsin])
    have hsin0 : sin (Θ y) = 0 :=
      hd0.unique ((hasDerivAt_const (y 0) (0 : ℝ)).congr_of_eventuallyEq
        ((hupd_mem 0).mono fun t ht => hfsin_zero ht))
    have hcos0 : -cos (Θ y) = 0 :=
      hd1.unique ((hasDerivAt_const (y 1) (0 : ℝ)).congr_of_eventuallyEq
        ((hupd_mem 1).mono fun t ht => hfsin_zero ht))
    have := Real.sin_sq_add_cos_sq (Θ y)
    rw [hsin0,neg_eq_zero.mp hcos0] at this
    norm_num at this
  have hfcos_cont : ContinuousOn fcos (ball p ρ) := fun y hy =>
    (((continuousAt_apply (0 : Fin 3) y).mul
        (Real.continuous_cos.continuousAt.comp (hΘ y hy).continuousAt)).add
      ((continuousAt_apply (1 : Fin 3) y).mul
        (Real.continuous_sin.continuousAt.comp (hΘ y hy).continuousAt))).continuousWithinAt
  have hfcos_sq (y) (hy : y ∈ ball p ρ) : fcos y ^ 2 = Heat.Weighted.r y ^ 2 := by
    have hz : y 0 * sin (Θ y) - y 1 * cos (Θ y) = 0 := hfsin_zero hy
    have h1 := Real.sin_sq_add_cos_sq (Θ y)
    rw [Heat.Weighted.r_sq]
    change (y 0 * cos (Θ y) + y 1 * sin (Θ y)) ^ 2 = y 0 ^ 2 + y 1 ^ 2
    linear_combination (y 0 ^ 2 + y 1 ^ 2) * h1 - (y 0 * sin (Θ y) - y 1 * cos (Θ y)) * hz
  have hfcos_pos : ∀ y ∈ ball p ρ, 0 < fcos y := by
    by_contra! hh
    obtain ⟨y,hy,hle⟩ := hh
    have hne : fcos y ≠ 0 := fun hz => by
      have hsq := hfcos_sq y hy
      rw [hz,zero_pow two_ne_zero] at hsq
      exact (sq_pos_of_pos (haway y hy)).ne' hsq.symm
    have hlt : fcos y < 0 := hle.lt_of_ne hne
    have hpos_x : 0 < fcos x := by
      change 0 < x 0 * cos (Θ x) + x 1 * sin (Θ x)
      rw [he hx,← hθ.x x hx,← hθ.y x hx]
      have := hθ.away x hx
      nlinarith [Real.sin_sq_add_cos_sq (θ x)]
    obtain ⟨z,hz,hz0⟩ := (hc.image fcos hfcos_cont).Icc_subset
      (mem_image_of_mem fcos hy) (mem_image_of_mem fcos (hs hx)) ⟨hlt.le,hpos_x.le⟩
    have hsq := hfcos_sq z hz
    rw [hz0,zero_pow two_ne_zero] at hsq
    exact (sq_pos_of_pos (haway z hz)).ne' hsq.symm
  refine ⟨ho,haway,hΘ,fun y hy => ?_,fun y hy => ?_⟩
  · have hc_eq : y 0 * cos (Θ y) + y 1 * sin (Θ y) = Heat.Weighted.r y :=
      (sq_eq_sq₀ (hfcos_pos y hy).le (haway y hy).le).mp (hfcos_sq y hy)
    have hs_eq : y 0 * sin (Θ y) - y 1 * cos (Θ y) = 0 := hfsin_zero hy
    linear_combination -cos (Θ y) * hc_eq - sin (Θ y) * hs_eq +
      y 0 * Real.sin_sq_add_cos_sq (Θ y)
  · have hc_eq : y 0 * cos (Θ y) + y 1 * sin (Θ y) = Heat.Weighted.r y :=
      (sq_eq_sq₀ (hfcos_pos y hy).le (haway y hy).le).mp (hfcos_sq y hy)
    have hs_eq : y 0 * sin (Θ y) - y 1 * cos (Θ y) = 0 := hfsin_zero hy
    linear_combination -sin (Θ y) * hc_eq + cos (Θ y) * hs_eq +
      y 1 * Real.sin_sq_add_cos_sq (Θ y)

end Spatial
end Moving
end Heat.Flows
