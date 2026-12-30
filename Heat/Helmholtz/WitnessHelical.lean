module

public import Heat.Helmholtz.WitnessConeODE

@[expose] public section

/-! Explicit Class 3 (helical rank-one) witness on the exact ball B_{1/10}(0)
from `subsec:triples-wit`:
  a = J_0(ρ), b = J_1(2ρ) cos(φ - z), c = J_1(3ρ) sin(φ - z),
with eigenvalues (-1, -5, -10). Written via the entire regularized
hypergeometric kernels in s = x^2 + y^2, all three modes are entire real-analytic
across the axis x = y = 0, killed by ∂_φ + ∂_z, and satisfy |J_{xy}(b, c)| > 1
everywhere on B_{1/10}(0). -/

noncomputable section
namespace Heat.Helmholtz.Witness
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

namespace Helical

open DistanceCone (kernel kernel_zero hasDerivAt_kernel analytic_kernel)

def s (p : Point) : ℝ := p 0 ^ 2 + p 1 ^ 2

def g (k : ℕ) (μ : ℝ) (t : ℝ) : ℝ :=
  (kernel k ((μ * t / 4 : ℝ) : ℂ)).re

def h2 (p : Point) : ℝ := p 0 * Real.cos (p 2) + p 1 * Real.sin (p 2)
def h3 (p : Point) : ℝ := p 1 * Real.cos (p 2) - p 0 * Real.sin (p 2)

def a (p : Point) : ℝ := g 0 (-1) (s p)
def b (p : Point) : ℝ := h2 p * g 1 (-4) (s p)
def c (p : Point) : ℝ := (3 / 2 : ℝ) * h3 p * g 1 (-9) (s p)

lemma kernel_rel1 (w : ℂ) : kernel 1 w = 2 * kernel 2 w + w * kernel 3 w := by
  have h := Complex.regularizedHGFun_zero_singleton_eq_mul_add_mul (u := (2 : ℂ)) (z := w)
  simp only [kernel, Nat.cast_one, Nat.cast_ofNat]
  rw [show (1 : ℂ) + 1 = 2 by norm_num, show (2 : ℂ) + 1 = 3 by norm_num]
  rw [show (2 : ℂ) + 1 = 3 by norm_num] at h
  rw [show (3 : ℂ) + 1 = 2 + 2 by norm_num]
  exact h

lemma hasDerivAt_g (k : ℕ) (μ t : ℝ) :
    HasDerivAt (g k μ) ((μ / 4) * g (k + 1) μ t) t := by
  unfold g
  exact DistanceCone.hasDerivAt_layer k μ t

lemma deriv_g (k : ℕ) (μ : ℝ) :
    deriv (g k μ) = fun t => (μ / 4) * g (k + 1) μ t :=
  funext fun t => (hasDerivAt_g k μ t).deriv

lemma deriv_deriv_g (k : ℕ) (μ : ℝ) :
    deriv (deriv (g k μ)) = fun t => (μ / 4) ^ 2 * g (k + 2) μ t := by
  rw [deriv_g]
  funext t
  simpa [pow_two, mul_assoc] using ((hasDerivAt_g (k + 1) μ t).const_mul (μ / 4)).deriv

lemma analytic_g (k : ℕ) (μ t : ℝ) : AnalyticAt ℝ (g k μ) t :=
  DistanceCone.analytic_layer k μ t

lemma smooth_g (k : ℕ) (μ t : ℝ) : ContDiffAt ℝ 2 (g k μ) t :=
  (analytic_g k μ t).contDiffAt (n := 2)

lemma ode_g1 (μ t : ℝ) :
    4 * (t * deriv (deriv (g 1 μ)) t + 2 * deriv (g 1 μ) t) = μ * g 1 μ t := by
  rw [deriv_deriv_g, deriv_g]
  have hr := congrArg Complex.re (kernel_rel1 ((μ * t / 4 : ℝ) : ℂ))
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofNat, Complex.im_ofNat] at hr
  unfold g
  rw [hr]
  ring

lemma analytic_s (p : Point) : AnalyticAt ℝ s p :=
  ((anaCoord analyticAt_id 0).pow 2).add ((anaCoord analyticAt_id 1).pow 2)

lemma smooth_s (p : Point) : ContDiffAt ℝ 2 s p := (analytic_s p).contDiffAt (n := 2)

lemma partials_s : Partials s (fun p => 2 * p 0) (fun p => 2 * p 1) (fun _ => 0) := by
  constructor <;> funext p <;> apply coordinate_of_deriv <;>
    simp [s, Function.update] <;> compute_derivative

lemma norm_s (p : Point) : gradient s p ⬝ᵥ gradient s p = 4 * s p := by
  rw [partials_s.grad, dot₃]; simp [s]; ring

lemma lap_s (p : Point) : laplacian s p = 4 := by
  rw [partials_s.trace (x := p) (r := 2) (s := 2) (t := 0)
    (by apply coordinate_of_deriv; simp [Function.update]; compute_derivative)
    (by apply coordinate_of_deriv; simp [Function.update]; compute_derivative)
    (by apply coordinate_of_deriv; exact hasDerivAt_const _ _)]
  norm_num

lemma smooth_h2 (p : Point) : ContDiffAt ℝ 2 h2 p := by unfold h2; fun_prop
lemma smooth_h3 (p : Point) : ContDiffAt ℝ 2 h3 p := by unfold h3; fun_prop

lemma analytic_h2 (p : Point) : AnalyticAt ℝ h2 p := by
  have hcs : AnalyticAt ℝ (fun x : Point => Real.cos (x 2)) p :=
    Real.analyticAt_cos.comp (f := fun x : Point => x 2) (anaCoord analyticAt_id 2)
  have hsn : AnalyticAt ℝ (fun x : Point => Real.sin (x 2)) p :=
    Real.analyticAt_sin.comp (f := fun x : Point => x 2) (anaCoord analyticAt_id 2)
  exact ((anaCoord analyticAt_id 0).mul hcs).add ((anaCoord analyticAt_id 1).mul hsn)

lemma analytic_h3 (p : Point) : AnalyticAt ℝ h3 p := by
  have hcs : AnalyticAt ℝ (fun x : Point => Real.cos (x 2)) p :=
    Real.analyticAt_cos.comp (f := fun x : Point => x 2) (anaCoord analyticAt_id 2)
  have hsn : AnalyticAt ℝ (fun x : Point => Real.sin (x 2)) p :=
    Real.analyticAt_sin.comp (f := fun x : Point => x 2) (anaCoord analyticAt_id 2)
  exact ((anaCoord analyticAt_id 1).mul hcs).sub ((anaCoord analyticAt_id 0).mul hsn)

lemma partials_h2 :
    Partials h2 (fun p => Real.cos (p 2)) (fun p => Real.sin (p 2)) (fun p => h3 p) := by
  constructor <;> funext p <;> apply coordinate_of_deriv <;>
    simp [h2, h3, Function.update] <;> compute_derivative

lemma partials_h3 :
    Partials h3 (fun p => -Real.sin (p 2)) (fun p => Real.cos (p 2)) (fun p => -h2 p) := by
  constructor <;> funext p <;> apply coordinate_of_deriv <;>
    simp [h2, h3, Function.update] <;> compute_derivative

lemma lap_h2 (p : Point) : laplacian h2 p = -h2 p := by
  rw [partials_h2.trace (x := p) (r := 0) (s := 0) (t := -h2 p)
    (by
      apply coordinate_of_deriv
      exact (hasDerivAt_const (p 0) (Real.cos (p 2))).congr_of_eventuallyEq
        (Eventually.of_forall fun t => by simp [Function.update]))
    (by
      apply coordinate_of_deriv
      exact (hasDerivAt_const (p 1) (Real.sin (p 2))).congr_of_eventuallyEq
        (Eventually.of_forall fun t => by simp [Function.update]))
    (by
      apply coordinate_of_deriv
      have := ((Real.hasDerivAt_cos (p 2)).const_mul (p 1)).sub
        ((Real.hasDerivAt_sin (p 2)).const_mul (p 0))
      exact (this.congr_deriv (by simp [h2]; ring)).congr_of_eventuallyEq
        (Eventually.of_forall fun t => by simp [h3, Function.update]))]
  ring

lemma lap_h3 (p : Point) : laplacian h3 p = -h3 p := by
  rw [partials_h3.trace (x := p) (r := 0) (s := 0) (t := -h3 p)
    (by
      apply coordinate_of_deriv
      exact (hasDerivAt_const (p 0) (-Real.sin (p 2))).congr_of_eventuallyEq
        (Eventually.of_forall fun t => by simp [Function.update]))
    (by
      apply coordinate_of_deriv
      exact (hasDerivAt_const (p 1) (Real.cos (p 2))).congr_of_eventuallyEq
        (Eventually.of_forall fun t => by simp [Function.update]))
    (by
      apply coordinate_of_deriv
      have := ((Real.hasDerivAt_cos (p 2)).const_mul (p 0)).add
        ((Real.hasDerivAt_sin (p 2)).const_mul (p 1))
      exact ((this.neg).congr_deriv (by simp [h3]; ring)).congr_of_eventuallyEq
        (Eventually.of_forall fun t => by simp [h2, Function.update]))]
  ring

lemma h2_s (p : Point) : gradient h2 p ⬝ᵥ gradient s p = 2 * h2 p := by
  rw [partials_h2.grad, partials_s.grad, dot₃]; simp [h2]; ring

lemma h3_s (p : Point) : gradient h3 p ⬝ᵥ gradient s p = 2 * h3 p := by
  rw [partials_h3.grad, partials_s.grad, dot₃]; simp [h3]; ring

lemma analytic_a (p : Point) : AnalyticAt ℝ a p :=
  (analytic_g 0 (-1) (s p)).comp (analytic_s p)

lemma analytic_b (p : Point) : AnalyticAt ℝ b p :=
  (analytic_h2 p).mul ((analytic_g 1 (-4) (s p)).comp (analytic_s p))

lemma analytic_c (p : Point) : AnalyticAt ℝ c p :=
  (analyticAt_const.mul (analytic_h3 p)).mul ((analytic_g 1 (-9) (s p)).comp (analytic_s p))

lemma eigen_a (B : Set Point) : EigenOn B a (-1) := by
  refine ⟨fun p _ => (analytic_a p).contDiffAt.contDiffWithinAt, fun p _ => ?_⟩
  change laplacian (g 0 (-1) ∘ s) p = _
  rw [Heat.Weighted.lap_scalar (smooth_s p) (smooth_g 0 (-1) (s p)), norm_s p, lap_s p]
  have hode := DistanceCone.ode_profile (-1) (s p)
  change 4 * (s p * deriv (deriv (g 0 (-1))) (s p) + deriv (g 0 (-1)) (s p)) =
    -1 * g 0 (-1) (s p) at hode
  unfold a
  linarith

private lemma eigen_h_g1 {h : Scalar} {μ : ℝ}
    (hh : ∀ p, ContDiffAt ℝ 2 h p) (hl : ∀ p, laplacian h p = -h p)
    (hhs : ∀ p, gradient h p ⬝ᵥ gradient s p = 2 * h p) (B : Set Point) :
    EigenOn B (fun p => h p * g 1 μ (s p)) (μ - 1) := by
  refine ⟨fun p _ => ((hh p).mul ((smooth_g 1 μ (s p)).comp p (smooth_s p))).contDiffWithinAt,
    fun p _ => ?_⟩
  have hg := smooth_g 1 μ (s p)
  have hcomp : ContDiffAt ℝ 2 (g 1 μ ∘ s) p := hg.comp p (smooth_s p)
  change laplacian (fun x => h x * (g 1 μ ∘ s) x) p = _
  rw [Heat.Weighted.lap_mul (hh p) hcomp, hl p,
    Heat.Weighted.lap_scalar (smooth_s p) hg,
    Heat.Weighted.grad_scalar ((smooth_s p).differentiableAt (by decide))
      (hg.differentiableAt (by decide)),
    dotProduct_smul, smul_eq_mul, hhs p, norm_s p, lap_s p]
  have hode := ode_g1 μ (s p)
  change -h p * g 1 μ (s p) + 2 * (deriv (g 1 μ) (s p) * (2 * h p)) +
      h p * (deriv (deriv (g 1 μ)) (s p) * (4 * s p) + deriv (g 1 μ) (s p) * 4) =
      (μ - 1) * (h p * g 1 μ (s p))
  linear_combination h p * hode

lemma eigen_b (B : Set Point) : EigenOn B b (-5) := by
  unfold b
  simpa [show (-4 : ℝ) - 1 = -5 by norm_num] using
    eigen_h_g1 (μ := -4) smooth_h2 lap_h2 h2_s B

lemma eigen_c (B : Set Point) : EigenOn B c (-10) := by
  have he := eigen_h_g1 (μ := -9) smooth_h3 lap_h3 h3_s B
  refine ⟨fun p _ => (analytic_c p).contDiffAt.contDiffWithinAt, fun p hp => ?_⟩
  have hc_eq : c = fun x => (3 / 2 : ℝ) * (h3 x * g 1 (-9) (s x)) := by
    funext x; unfold c; ring
  rw [hc_eq, Heat.Weighted.lap_mul (f := fun _ : Point => (3 / 2 : ℝ))
    (g := fun x : Point => h3 x * g 1 (-9) (s x)) contDiffAt_const
    ((smooth_h3 p).mul ((smooth_g 1 (-9) (s p)).comp p (smooth_s p)))]
  have hlc : laplacian (fun _ : Point => (3 / 2 : ℝ)) p = 0 := by simp [laplacian, coordinate]
  have hgc : gradient (fun _ : Point => (3 / 2 : ℝ)) p = 0 := by
    funext i; simp [gradient, coordinate]
  rw [hlc, hgc, zero_mul, zero_dotProduct, mul_zero, zero_add, zero_add, he.2 p hp]
  ring

lemma kills_a (B : Set Point) : Kills B ![0, 0, 1] ![0, 0, 1] a := by
  intro p _
  change (motion ![0, 0, 1] ![0, 0, 1] p) ⬝ᵥ gradient (g 0 (-1) ∘ s) p = 0
  rw [Heat.Weighted.grad_scalar ((smooth_s p).differentiableAt (by decide))
    ((smooth_g 0 (-1) (s p)).differentiableAt (by decide)),
    dotProduct_smul, smul_eq_mul, partials_s.grad, motion, cross_apply, dot₃]
  simp only [Pi.add_apply, Matrix.cons_val]
  ring

lemma kills_b (B : Set Point) : Kills B ![0, 0, 1] ![0, 0, 1] b := by
  intro p _
  change (motion ![0, 0, 1] ![0, 0, 1] p) ⬝ᵥ gradient (fun x => h2 x * (g 1 (-4) ∘ s) x) p = 0
  rw [Heat.Weighted.grad_mul ((smooth_h2 p).differentiableAt (by decide))
      (((smooth_g 1 (-4) (s p)).comp p (smooth_s p)).differentiableAt (by decide)),
    Heat.Weighted.grad_scalar ((smooth_s p).differentiableAt (by decide))
      ((smooth_g 1 (-4) (s p)).differentiableAt (by decide)),
    dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, smul_eq_mul, partials_h2.grad, partials_s.grad, motion, cross_apply, dot₃, dot₃]
  simp only [Pi.add_apply, Matrix.cons_val, h3, h2]
  ring

lemma kills_c (B : Set Point) : Kills B ![0, 0, 1] ![0, 0, 1] c := by
  intro p _
  have hc_eq : c = fun x => (3 / 2 : ℝ) * (h3 x * (g 1 (-9) ∘ s) x) := by
    funext x; unfold c; dsimp only [Function.comp_apply]; ring
  change (motion ![0, 0, 1] ![0, 0, 1] p) ⬝ᵥ gradient c p = 0
  rw [hc_eq, Heat.Weighted.grad_mul (f := fun _ : Point => (3 / 2 : ℝ))
      (g := fun x : Point => h3 x * (g 1 (-9) ∘ s) x) (differentiableAt_const _)
      (((smooth_h3 p).mul ((smooth_g 1 (-9) (s p)).comp p (smooth_s p))).differentiableAt (by decide)),
    Heat.Weighted.grad_mul ((smooth_h3 p).differentiableAt (by decide))
      (((smooth_g 1 (-9) (s p)).comp p (smooth_s p)).differentiableAt (by decide)),
    Heat.Weighted.grad_scalar ((smooth_s p).differentiableAt (by decide))
      ((smooth_g 1 (-9) (s p)).differentiableAt (by decide))]
  have hgc : gradient (fun _ : Point => (3 / 2 : ℝ)) p = 0 := by
    funext i; simp [gradient, coordinate]
  rw [hgc, smul_zero, zero_add, dotProduct_smul, dotProduct_add, dotProduct_smul,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    partials_h3.grad, partials_s.grad, motion, cross_apply, dot₃, dot₃]
  simp only [Pi.add_apply, Matrix.cons_val, h2, h3]
  ring

/-! Elementary bounds on `kernel k (-t)` for `0 ≤ t ≤ 1/20` via `|kernel k (-t)| ≤ exp t`. -/

private lemma norm_kernel_le (k : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    |(kernel k ((-t : ℝ) : ℂ)).re| ≤ Real.exp t := by
  refine (Complex.abs_re_le_norm _).trans ?_
  have hc (m : ℕ) : ‖Complex.regularizedHGFunCoeff 0 {(k : ℂ) + 1} m‖ ≤ (m.factorial : ℝ)⁻¹ := by
    simp only [Complex.regularizedHGFunCoeff, Multiset.map_zero, Multiset.prod_zero,
      Multiset.map_singleton, Multiset.prod_singleton, one_div, norm_inv, norm_mul,
      Complex.norm_natCast]
    have hgm : Complex.Gamma ((k : ℂ) + 1 + m) = ((k + m).factorial : ℂ) := by
      have : (k : ℂ) + 1 + m = ((k + m : ℕ) : ℂ) + 1 := by push_cast; ring
      rw [this, Complex.Gamma_nat_eq_factorial]
    rw [hgm, Complex.norm_natCast]
    have hge1 : (1 : ℝ) ≤ ((k + m).factorial : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos (k + m))
    have hmf : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
    rw [mul_inv, mul_comm]
    exact mul_le_of_le_one_left (inv_nonneg.mpr hmf.le) (inv_le_one_of_one_le₀ hge1)
  have he : HasSum (fun m : ℕ => t ^ m / (m.factorial : ℝ)) (Real.exp t) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact (Real.summable_pow_div_factorial t).hasSum
  have hterm (m : ℕ) :
      ‖Complex.regularizedHGFunCoeff 0 {(k : ℂ) + 1} m * ((-t : ℝ) : ℂ) ^ m‖ ≤
        t ^ m / (m.factorial : ℝ) := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg ht,
      div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (hc m) (pow_nonneg ht m)
  have hsumm : Summable (fun m : ℕ =>
      ‖Complex.regularizedHGFunCoeff 0 {(k : ℂ) + 1} m * ((-t : ℝ) : ℂ) ^ m‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm he.summable
  have hdef : kernel k ((-t : ℝ) : ℂ) =
      ∑' m : ℕ, Complex.regularizedHGFunCoeff 0 {(k : ℂ) + 1} m * ((-t : ℝ) : ℂ) ^ m := by
    rw [kernel, Complex.regularizedHGFun]
    simp [FormalMultilinearSeries.sum, Complex.regularizedHGFunSeries,
      FormalMultilinearSeries.ofScalars, smul_eq_mul, mul_comm]
  rw [hdef]
  exact (norm_tsum_le_tsum_norm hsumm).trans (hasSum_le hterm hsumm.hasSum he)

private lemma mvt_kernel_bound (k : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 20) :
    |(kernel k ((-t : ℝ) : ℂ)).re - ((k.factorial : ℝ)⁻¹)| ≤ 2 * t := by
  have hd (x : ℝ) :
      HasDerivAt (fun r : ℝ => (kernel k ((-r : ℝ) : ℂ)).re)
        (-(kernel (k + 1) ((-x : ℝ) : ℂ)).re) x := by
    have hc := (hasDerivAt_kernel k ((-x : ℝ) : ℂ)).comp x ((hasDerivAt_id' x).neg.ofReal_comp)
    refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hc).congr_deriv ?_
    change (kernel (k + 1) ((-x : ℝ) : ℂ) * ((-1 : ℝ) : ℂ)).re = _
    rw [show ((-1 : ℝ) : ℂ) = -1 by norm_num]
    simp
  have hbound : ∀ x ∈ Icc 0 t, ‖-(kernel (k + 1) ((-x : ℝ) : ℂ)).re‖ ≤ 2 := by
    intro x hx
    rw [norm_neg, Real.norm_eq_abs]
    refine (norm_kernel_le (k + 1) x hx.1).trans ?_
    have hexp : Real.exp x ≤ Real.exp (1 / 20) := Real.exp_le_exp.mpr (hx.2.trans ht1)
    exact hexp.trans (by
      have := Real.exp_one_lt_d9
      have h1 : Real.exp (1 / 20) ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr (by norm_num)
      have h2 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_natCast_mul]; norm_num
      nlinarith [Real.exp_pos (1 / 2)])
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r : ℝ => (kernel k ((-r : ℝ) : ℂ)).re)
    (fun x _ => (hd x).hasDerivWithinAt) hbound (convex_Icc 0 t)
    (left_mem_Icc.mpr ht0) (right_mem_Icc.mpr ht0)
  have hz : (kernel k ((-(0 : ℝ) : ℝ) : ℂ)).re = (k.factorial : ℝ)⁻¹ := by
    simp [kernel_zero]
  rw [hz] at hmv
  simpa [Real.norm_eq_abs, abs_of_nonneg ht0] using hmv

lemma jacobian_bc_gt_one {p : Point} (hp : p ∈ ball 0 (1 / 10)) :
    1 < (gradient b p ⨯₃ gradient c p) 2 := by
  have hs0 : 0 ≤ s p := by unfold s; positivity
  have hs1 : s p ≤ 1 / 100 := by
    have hd : (p 0 - 0) ^ 2 + (p 1 - 0) ^ 2 + (p 2 - 0) ^ 2 < (1 / 10 : ℝ) ^ 2 := hp.2
    unfold s; nlinarith [sq_nonneg (p 2)]
  have hb_grad : gradient b p =
      g 1 (-4) (s p) • gradient h2 p + (h2 p * deriv (g 1 (-4)) (s p)) • gradient s p := by
    change gradient (fun x => h2 x * (g 1 (-4) ∘ s) x) p = _
    rw [Heat.Weighted.grad_mul ((smooth_h2 p).differentiableAt (by decide))
        (((smooth_g 1 (-4) (s p)).comp p (smooth_s p)).differentiableAt (by decide)),
      Heat.Weighted.grad_scalar ((smooth_s p).differentiableAt (by decide))
        ((smooth_g 1 (-4) (s p)).differentiableAt (by decide)), smul_smul]
    rfl
  have hc_grad : gradient c p =
      ((3 / 2 : ℝ) * g 1 (-9) (s p)) • gradient h3 p +
      ((3 / 2 : ℝ) * h3 p * deriv (g 1 (-9)) (s p)) • gradient s p := by
    have hc_eq : c = fun x => (3 / 2 : ℝ) * (h3 x * (g 1 (-9) ∘ s) x) := by
      funext x; unfold c; dsimp only [Function.comp_apply]; ring
    rw [hc_eq, Heat.Weighted.grad_mul (differentiableAt_const _)
        (((smooth_h3 p).mul ((smooth_g 1 (-9) (s p)).comp p (smooth_s p))).differentiableAt (by decide)),
      Heat.Weighted.grad_mul ((smooth_h3 p).differentiableAt (by decide))
        (((smooth_g 1 (-9) (s p)).comp p (smooth_s p)).differentiableAt (by decide)),
      Heat.Weighted.grad_scalar ((smooth_s p).differentiableAt (by decide))
        ((smooth_g 1 (-9) (s p)).differentiableAt (by decide))]
    have hgc : gradient (fun _ : Point => (3 / 2 : ℝ)) p = 0 := by
      funext i; simp [gradient, coordinate]
    rw [hgc, smul_zero, zero_add, smul_add, smul_smul, smul_smul, smul_smul]
    rfl
  let u2 := g 1 (-4) (s p)
  let u3 := (3 / 2 : ℝ) * g 1 (-9) (s p)
  let v2 := deriv (g 1 (-4)) (s p)
  let v3 := (3 / 2 : ℝ) * deriv (g 1 (-9)) (s p)
  have hJ : (gradient b p ⨯₃ gradient c p) 2 =
      u2 * u3 + 2 * (u2 * v3 * h3 p ^ 2 + u3 * v2 * h2 p ^ 2) := by
    rw [hb_grad, hc_grad, partials_h2.grad, partials_h3.grad, partials_s.grad, cross_apply]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, h2, h3]
    change _ = g 1 (-4) (s p) * (3 / 2 * g 1 (-9) (s p)) +
      2 * (g 1 (-4) (s p) * (3 / 2 * deriv (g 1 (-9)) (s p)) *
          (p 1 * Real.cos (p 2) - p 0 * Real.sin (p 2)) ^ 2 +
        3 / 2 * g 1 (-9) (s p) * deriv (g 1 (-4)) (s p) *
          (p 0 * Real.cos (p 2) + p 1 * Real.sin (p 2)) ^ 2)
    linear_combination
      (g 1 (-4) (s p) * (3 / 2 * g 1 (-9) (s p))) * (Real.cos_sq_add_sin_sq (p 2))
  rw [hJ]
  have hu2_b := mvt_kernel_bound 1 hs0 (by linarith)
  have hu3_b := mvt_kernel_bound 1 (show 0 ≤ (9 / 4 : ℝ) * s p by linarith) (by linarith)
  have hv2_b := norm_kernel_le 2 (s p) hs0
  have hv3_b := norm_kernel_le 2 ((9 / 4 : ℝ) * s p) (by linarith)
  have he2 : u2 = (kernel 1 ((-(s p) : ℝ) : ℂ)).re := by
    unfold u2 g
    have : ((-4 * s p / 4 : ℝ) : ℂ) = ((-(s p) : ℝ) : ℂ) := by congr 1; ring
    rw [this]
  have he3 : u3 = (3 / 2 : ℝ) * (kernel 1 ((-((9 / 4 : ℝ) * s p) : ℝ) : ℂ)).re := by
    unfold u3 g
    have : ((-9 * s p / 4 : ℝ) : ℂ) = ((-((9 / 4 : ℝ) * s p) : ℝ) : ℂ) := by congr 1; ring
    rw [this]
  have hf2 : v2 = -(kernel 2 ((-(s p) : ℝ) : ℂ)).re := by
    unfold v2; rw [deriv_g]; dsimp only; unfold g
    rw [show ((-4 : ℝ) / 4) = -1 by norm_num, neg_one_mul]
    have : ((-4 * s p / 4 : ℝ) : ℂ) = ((-(s p) : ℝ) : ℂ) := by congr 1; ring
    rw [this]
  have hf3 : v3 = -(27 / 8 : ℝ) * (kernel 2 ((-((9 / 4 : ℝ) * s p) : ℝ) : ℂ)).re := by
    unfold v3; rw [deriv_g]; dsimp only; unfold g
    have : ((-9 * s p / 4 : ℝ) : ℂ) = ((-((9 / 4 : ℝ) * s p) : ℝ) : ℂ) := by congr 1; ring
    rw [this]; ring
  have h1_lo : 98 / 100 ≤ u2 := by
    rw [he2]
    have hb : |(kernel 1 ((-(s p) : ℝ) : ℂ)).re - 1| ≤ 2 * s p := by
      simpa using hu2_b
    linarith [(abs_le.mp hb).1]
  have h1_hi : u2 ≤ 102 / 100 := by
    rw [he2]
    have hb : |(kernel 1 ((-(s p) : ℝ) : ℂ)).re - 1| ≤ 2 * s p := by
      simpa using hu2_b
    linarith [(abs_le.mp hb).2]
  have h2_lo : 143 / 100 ≤ u3 := by
    rw [he3]
    have hb : |(kernel 1 ((-((9 / 4 : ℝ) * s p) : ℝ) : ℂ)).re - 1| ≤ 2 * ((9 / 4 : ℝ) * s p) := by
      simpa using hu3_b
    linarith [(abs_le.mp hb).1]
  have h2_hi : u3 ≤ 157 / 100 := by
    rw [he3]
    have hb : |(kernel 1 ((-((9 / 4 : ℝ) * s p) : ℝ) : ℂ)).re - 1| ≤ 2 * ((9 / 4 : ℝ) * s p) := by
      simpa using hu3_b
    linarith [(abs_le.mp hb).2]
  have h3_b : |v2| ≤ 2 := by
    rw [hf2, abs_neg]
    exact hv2_b.trans (by
      have h1 : Real.exp (s p) ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr (by linarith)
      have h2 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_natCast_mul]; norm_num
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2)])
  have h4_b : |v3| ≤ 7 := by
    rw [hf3, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 27 / 8)]
    have hexp : Real.exp ((9 / 4 : ℝ) * s p) ≤ 2 := by
      have h1 : Real.exp ((9 / 4 : ℝ) * s p) ≤ Real.exp (1 / 2) :=
        Real.exp_le_exp.mpr (by linarith)
      have h2 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_natCast_mul]; norm_num
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2)]
    linarith [hv3_b.trans hexp]
  have hv2_lo : -2 ≤ v2 := (abs_le.mp h3_b).1
  have hv3_lo : -7 ≤ v3 := (abs_le.mp h4_b).1
  have hsum : h2 p ^ 2 + h3 p ^ 2 = s p := by
    unfold h2 h3 s
    linear_combination (p 0 ^ 2 + p 1 ^ 2) * (Real.cos_sq_add_sin_sq (p 2))
  have hh2_le : h2 p ^ 2 ≤ s p := by nlinarith [sq_nonneg (h3 p)]
  have hh3_le : h3 p ^ 2 ≤ s p := by nlinarith [sq_nonneg (h2 p)]
  have hprod : 140 / 100 ≤ u2 * u3 := by nlinarith
  have hterm1 : -8 * s p ≤ u2 * v3 * h3 p ^ 2 := by
    have : -8 ≤ u2 * v3 := by nlinarith
    nlinarith [sq_nonneg (h3 p)]
  have hterm2 : -4 * s p ≤ u3 * v2 * h2 p ^ 2 := by
    have : -4 ≤ u3 * v2 := by nlinarith
    nlinarith [sq_nonneg (h2 p)]
  nlinarith

lemma regular_bc {p : Point} (hp : p ∈ ball 0 (1 / 10)) : regular b c p := by
  intro he
  have h2 := congrFun he 2
  rw [Pi.zero_apply] at h2
  linarith [jacobian_bc_gt_one hp]

theorem triple : Triple (ball 0 (1 / 10)) a b c (-1) (-5) (-10) := by
  refine ⟨by norm_num, eigen_a _, eigen_b _, eigen_c _, fun p hp => ?_⟩
  have hr : regular b c p := regular_bc hp
  let m : Point := motion ![0, 0, 1] ![0, 0, 1] p
  have hm : m ≠ 0 := by
    intro h; have := congrFun h 2; simp [m, motion, cross_apply] at this
  have hbm : m ⬝ᵥ gradient b p = 0 := kills_b _ p (mem_univ p)
  have hcm : m ⬝ᵥ gradient c p = 0 := kills_c _ p (mem_univ p)
  have ham : m ⬝ᵥ gradient a p = 0 := kills_a _ p (mem_univ p)
  let n : Point := gradient b p ⨯₃ gradient c p
  have hcross_par : n ⨯₃ m = 0 := by
    rw [cross_cross_eq_smul_sub_smul, dotProduct_comm (gradient b p) m, hbm,
      dotProduct_comm (gradient c p) m, hcm, zero_smul, zero_smul, sub_zero]
  obtain ⟨t, ht⟩ := Heat.Helmholtz.parallel hcross_par hr
  have hdot : gradient a p ⬝ᵥ n = 0 := by
    have htn : t ≠ 0 := fun h => hm (by simp [ht, h])
    rw [ht, smul_dotProduct, smul_eq_mul] at ham
    rw [dotProduct_comm]
    exact (mul_eq_zero.mp ham).resolve_left htn
  have hn : n ⬝ᵥ n ≠ 0 := (dot_pos hr).ne'
  let gb := gradient b p
  let gc := gradient c p
  let ga := gradient a p
  let c1 := (ga ⨯₃ gc) ⬝ᵥ n / (n ⬝ᵥ n)
  let c2 := (gb ⨯₃ ga) ⬝ᵥ n / (n ⬝ᵥ n)
  have hdecomp : ga = c1 • gb + c2 • gc := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, c1, c2]
    field_simp [hn]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, n, gb, gc, ga, dot₃, cross_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons] at hdot ⊢
      linear_combination (gb 1 * gc 2 - gb 2 * gc 1) * hdot
    · simp only [Fin.mk_one, Fin.isValue, n, gb, gc, ga, dot₃, cross_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons] at hdot ⊢
      linear_combination (gb 2 * gc 0 - gb 0 * gc 2) * hdot
    · simp only [Fin.reduceFinMk, Fin.isValue, n, gb, gc, ga, dot₃, cross_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons] at hdot ⊢
      linear_combination (gb 0 * gc 1 - gb 1 * gc 0) * hdot
  have hperm : ({gradient a p, gradient b p, gradient c p} : Set Point) =
      {gradient b p, gradient c p, gradient a p} := by ext; simp [or_comm, or_left_comm]
  unfold planeRank
  rw [hperm]
  exact plane_of_regular hr hdecomp

theorem class_three :
    let B := ball 0 (1 / 10)
    Triple B a b c (-1) (-5) (-10) ∧
    (∀ p ∈ B, 1 < (gradient b p ⨯₃ gradient c p) 2) ∧
    (∀ p ∈ B, motion ![0, 0, 1] ![0, 0, 1] p ≠ 0) ∧
    Kills B ![0, 0, 1] ![0, 0, 1] a ∧
    Kills B ![0, 0, 1] ![0, 0, 1] b ∧
    Kills B ![0, 0, 1] ![0, 0, 1] c ∧
    genericRank B a b c = 1 ∧
    Belongs B a b c .one := by
  intro B
  have hBopen : IsOpen B := open_ball 0 (1 / 10)
  have hBpre : IsPreconnected B := preconnected_ball 0 (1 / 10)
  have hR : (0 : ℝ) < 1 / 10 := by norm_num
  have hBne : B.Nonempty := ⟨0, mem_ball hR⟩
  have hnz : ∀ p ∈ B, motion ![0, 0, 1] ![0, 0, 1] p ≠ 0 := fun p _ h => by
    have := congrFun h 2; simp [motion, cross_apply] at this
  have hrk : genericRank B a b c = 1 :=
    (nonvanishing_iff_one triple hBopen hBpre hBne).mp
      ⟨![0, 0, 1], ![0, 0, 1], hnz, fun p _ => kills_a _ p (mem_univ p),
        fun p _ => kills_b _ p (mem_univ p), fun p _ => kills_c _ p (mem_univ p)⟩
  let q0 : Point := ![1 / 20, 1 / 20, 0]
  have hq0 : q0 ∈ B := ⟨hR, by norm_num [q0]⟩
  have hg1_pos (μ : ℝ) (hμ : -9 ≤ μ) (hμ0 : μ ≤ 0) : 0 < g 1 μ (s q0) := by
    have hs0 : s q0 = 1 / 200 := by norm_num [s, q0]
    have ht0 : 0 ≤ (-μ) * s q0 / 4 := by rw [hs0]; linarith
    have ht1 : (-μ) * s q0 / 4 ≤ 1 / 20 := by rw [hs0]; linarith
    have hb := mvt_kernel_bound 1 ht0 ht1
    have he : g 1 μ (s q0) = (kernel 1 (((-((-μ) * s q0 / 4) : ℝ) : ℂ))).re := by
      unfold g; congr 2; push_cast; ring
    have harg : (kernel 1 (-(-(↑μ * ↑(s q0)) / 4))).re =
        (kernel 1 (((-((-μ) * s q0 / 4) : ℝ) : ℂ))).re := by
      congr 2; push_cast; ring
    rw [he, ← harg]
    norm_num at hb
    linarith [(abs_le.mp hb).1]
  have hda : 0 < -deriv (g 0 (-1)) (s q0) := by
    rw [deriv_g]
    have := hg1_pos (-1) (by norm_num) (by norm_num)
    linarith
  have h_ab : regular a b q0 := by
    intro he
    have h1 := congrFun he 1
    have ha_g : gradient a q0 = deriv (g 0 (-1)) (s q0) • gradient s q0 :=
      Heat.Weighted.grad_scalar ((smooth_s q0).differentiableAt (by decide))
        ((smooth_g 0 (-1) (s q0)).differentiableAt (by decide))
    have hb_g : gradient b q0 =
        g 1 (-4) (s q0) • gradient h2 q0 +
        (h2 q0 * deriv (g 1 (-4)) (s q0)) • gradient s q0 := by
      change gradient (fun x => h2 x * (g 1 (-4) ∘ s) x) q0 = _
      rw [Heat.Weighted.grad_mul ((smooth_h2 q0).differentiableAt (by decide))
          (((smooth_g 1 (-4) (s q0)).comp q0 (smooth_s q0)).differentiableAt (by decide)),
        Heat.Weighted.grad_scalar ((smooth_s q0).differentiableAt (by decide))
          ((smooth_g 1 (-4) (s q0)).differentiableAt (by decide)), smul_smul]
      rfl
    rw [ha_g, hb_g, partials_s.grad, partials_h2.grad, cross_apply] at h1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, q0, h2, h3,
      Real.cos_zero, Real.sin_zero, Pi.zero_apply] at h1
    have hg1 := hg1_pos (-4) (by norm_num) (by norm_num)
    simp only [q0] at hda hg1
    nlinarith
  have h_ca : regular c a q0 := by
    intro he
    have hz0 := congrFun he 0
    have ha_g : gradient a q0 = deriv (g 0 (-1)) (s q0) • gradient s q0 :=
      Heat.Weighted.grad_scalar ((smooth_s q0).differentiableAt (by decide))
        ((smooth_g 0 (-1) (s q0)).differentiableAt (by decide))
    have hc_g : gradient c q0 =
        ((3 / 2 : ℝ) * g 1 (-9) (s q0)) • gradient h3 q0 +
        ((3 / 2 : ℝ) * h3 q0 * deriv (g 1 (-9)) (s q0)) • gradient s q0 := by
      have hc_eq : c = fun x => (3 / 2 : ℝ) * (h3 x * (g 1 (-9) ∘ s) x) := by
        funext x; unfold c; dsimp only [Function.comp_apply]; ring
      rw [hc_eq, Heat.Weighted.grad_mul (differentiableAt_const _)
          (((smooth_h3 q0).mul ((smooth_g 1 (-9) (s q0)).comp q0 (smooth_s q0))).differentiableAt (by decide)),
        Heat.Weighted.grad_mul ((smooth_h3 q0).differentiableAt (by decide))
          (((smooth_g 1 (-9) (s q0)).comp q0 (smooth_s q0)).differentiableAt (by decide)),
        Heat.Weighted.grad_scalar ((smooth_s q0).differentiableAt (by decide))
          ((smooth_g 1 (-9) (s q0)).differentiableAt (by decide))]
      have hgc : gradient (fun _ : Point => (3 / 2 : ℝ)) q0 = 0 := by
        funext i; simp [gradient, coordinate]
      rw [hgc, smul_zero, zero_add, smul_add, smul_smul, smul_smul, smul_smul]
      rfl
    rw [ha_g, hc_g, partials_s.grad, partials_h3.grad, cross_apply] at hz0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, q0, Helical.h2, h3,
      Real.cos_zero, Real.sin_zero, Pi.zero_apply] at hz0
    have hg1 := hg1_pos (-9) (by norm_num) (by norm_num)
    simp only [q0] at hda hg1
    nlinarith
  obtain ⟨hv, hi⟩ := independent_at hBopen hq0 h_ab (regular_bc hq0) h_ca
  exact ⟨triple, fun _ hp => jacobian_bc_gt_one hp, hnz,
    fun p _ => kills_a _ p (mem_univ p),
    fun p _ => kills_b _ p (mem_univ p),
    fun p _ => kills_c _ p (mem_univ p),
    hrk, ⟨hv, hi, hrk⟩⟩

end Helical

end Heat.Helmholtz.Witness
