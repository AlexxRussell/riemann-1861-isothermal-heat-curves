module

public import Heat.Helmholtz.Bessel
public import Heat.Helmholtz.WitnessRanks

@[expose] public section

/-! Entire real-analytic solutions of 4(q f'' + f') = μ f for every real μ.
Using the regularized hypergeometric kernel gives global solutions across q = 0
with explicit initial values f(0) = 1 and f'(0) = μ/4, so distinct eigenvalues
have a nonzero Wronskian on every nonempty open interval. -/

noncomputable section
namespace Heat.Helmholtz.Witness
open Real Set Filter
open scoped Topology ContDiff

namespace DistanceCone

def kernel (k : ℕ) (w : ℂ) : ℂ :=
  Complex.regularizedHGFun 0 {(k : ℂ) + 1} w

def profile (μ q : ℝ) : ℝ :=
  (kernel 0 ((μ * q / 4 : ℝ) : ℂ)).re

def wronskian (f g : ℝ → ℝ) (q : ℝ) : ℝ :=
  f q * deriv g q - deriv f q * g q

lemma kernel_zero (k : ℕ) : kernel k 0 = (k.factorial : ℂ)⁻¹ := by
  simp [kernel, Complex.regularizedHGFunCoeff, Complex.Gamma_nat_eq_factorial]

lemma hasDerivAt_kernel (k : ℕ) (w : ℂ) : HasDerivAt (kernel k) (kernel (k + 1) w) w := by
  have h := Complex.hasDerivAt_regularizedHGFun (a := 0) (b := {(k : ℂ) + 1}) (z := w) (by simp)
  simp only [Multiset.map_zero, Multiset.prod_zero, one_mul, Multiset.map_singleton] at h
  unfold kernel
  simpa only [Nat.cast_add, Nat.cast_one] using h

lemma kernel_relation (w : ℂ) : kernel 0 w = kernel 1 w + w * kernel 2 w := by
  have h := Complex.regularizedHGFun_zero_singleton_eq_mul_add_mul (u := (1 : ℂ)) (z := w)
  simp only [one_mul] at h
  simp only [kernel, Nat.cast_zero, zero_add, Nat.cast_one, Nat.cast_ofNat]
  rw [show (2 : ℂ) + 1 = 1 + 2 by norm_num]
  exact h

lemma analytic_kernel (k : ℕ) (w : ℂ) : AnalyticAt ℂ (kernel k) w :=
  (Complex.analyticOnNhd_iff_differentiableOn isOpen_univ).mpr
    (fun z _ => (hasDerivAt_kernel k z).differentiableAt.differentiableWithinAt) w (mem_univ w)

lemma hasDerivAt_layer (k : ℕ) (μ q : ℝ) :
    HasDerivAt (fun x : ℝ => (kernel k ((μ * x / 4 : ℝ) : ℂ)).re)
      ((μ / 4) * (kernel (k + 1) ((μ * q / 4 : ℝ) : ℂ)).re) q := by
  have hs : HasDerivAt (fun x : ℝ => μ * x / 4) (μ / 4) q := by
    simpa [mul_div_assoc] using ((hasDerivAt_id' q).const_mul μ).div_const 4
  have hc : HasDerivAt (fun x : ℝ => kernel k ((μ * x / 4 : ℝ) : ℂ))
      (kernel (k + 1) ((μ * q / 4 : ℝ) : ℂ) * ((μ / 4 : ℝ) : ℂ)) q :=
    (hasDerivAt_kernel k _).comp q hs.ofReal_comp
  have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt q hc
  refine hr.congr_deriv ?_
  change (kernel (k + 1) ((μ * q / 4 : ℝ) : ℂ) * ((μ / 4 : ℝ) : ℂ)).re = _
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, mul_comm]

lemma deriv_profile (μ : ℝ) :
    deriv (profile μ) = fun q => (μ / 4) * (kernel 1 ((μ * q / 4 : ℝ) : ℂ)).re :=
  funext fun q => (hasDerivAt_layer 0 μ q).deriv

lemma deriv_deriv_profile (μ : ℝ) :
    deriv (deriv (profile μ)) =
      fun q => (μ / 4) ^ 2 * (kernel 2 ((μ * q / 4 : ℝ) : ℂ)).re := by
  rw [deriv_profile]
  funext q
  have hd := (hasDerivAt_layer 1 μ q).const_mul (μ / 4)
  simpa [pow_two, mul_assoc] using hd.deriv

lemma profile_zero (μ : ℝ) : profile μ 0 = 1 := by
  simp [profile, kernel_zero]

lemma deriv_profile_zero (μ : ℝ) : deriv (profile μ) 0 = μ / 4 := by
  rw [deriv_profile]
  simp [kernel_zero]

lemma ode_profile (μ q : ℝ) :
    4 * (q * deriv (deriv (profile μ)) q + deriv (profile μ) q) = μ * profile μ q := by
  rw [deriv_deriv_profile, deriv_profile, profile]
  have hr := congrArg Complex.re (kernel_relation ((μ * q / 4 : ℝ) : ℂ))
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] at hr
  rw [hr]
  ring

lemma analytic_layer (k : ℕ) (μ q : ℝ) :
    AnalyticAt ℝ (fun x : ℝ => (kernel k ((μ * x / 4 : ℝ) : ℂ)).re) q := by
  have hk : AnalyticAt ℝ (kernel k) ((μ * q / 4 : ℝ) : ℂ) :=
    (analytic_kernel k _).restrictScalars
  have hs : AnalyticAt ℝ (fun x : ℝ => ((μ * x / 4 : ℝ) : ℂ)) q :=
    (Complex.ofRealCLM.analyticAt _).comp
      ((analyticAt_const.mul analyticAt_id).div_const (c := (4 : ℝ)))
  have hcomp : AnalyticAt ℝ (fun x : ℝ => kernel k ((μ * x / 4 : ℝ) : ℂ)) q :=
    AnalyticAt.comp (g := kernel k) (f := fun x : ℝ => ((μ * x / 4 : ℝ) : ℂ)) hk hs
  exact (Complex.reCLM.analyticAt _).comp hcomp

lemma analytic_profile (μ q : ℝ) : AnalyticAt ℝ (profile μ) q :=
  analytic_layer 0 μ q

lemma smooth_profile (μ q : ℝ) : ContDiffAt ℝ 2 (profile μ) q :=
  (analytic_profile μ q).contDiffAt (n := 2)

lemma wronskian_zero (μ ν : ℝ) :
    wronskian (profile μ) (profile ν) 0 = (ν - μ) / 4 := by
  rw [wronskian, profile_zero, profile_zero, deriv_profile_zero, deriv_profile_zero]
  ring

lemma analytic_wronskian (μ ν q : ℝ) :
    AnalyticAt ℝ (wronskian (profile μ) (profile ν)) q := by
  unfold wronskian
  rw [deriv_profile, deriv_profile]
  exact ((analytic_profile μ q).mul (analyticAt_const.mul (analytic_layer 1 ν q))).sub
    ((analyticAt_const.mul (analytic_layer 1 μ q)).mul (analytic_profile ν q))

lemma nonzero_of_analytic {f : ℝ → ℝ} (ha : ∀ q, AnalyticAt ℝ f q) (hne : f 0 ≠ 0)
    {I : Set ℝ} (ho : IsOpen I) (hi : I.Nonempty) : ∃ q ∈ I, f q ≠ 0 := by
  obtain ⟨q₀, hq₀⟩ := hi
  by_contra! hz
  have hg : AnalyticOnNhd ℝ f univ := fun q _ => ha q
  have hzero := hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_univ : Convex ℝ (univ : Set ℝ)).isPreconnected (mem_univ q₀)
    ((ho.eventually_mem hq₀).mono hz) (mem_univ 0)
  exact hne hzero

lemma profile_nonzero_near (μ : ℝ) {I : Set ℝ} (ho : IsOpen I) (hi : I.Nonempty) :
    ∃ q ∈ I, profile μ q ≠ 0 :=
  nonzero_of_analytic (analytic_profile μ) (by rw [profile_zero]; norm_num) ho hi

lemma wronskian_nonzero_near {μ ν : ℝ} (h : μ ≠ ν) {I : Set ℝ}
    (ho : IsOpen I) (hi : I.Nonempty) :
    ∃ q ∈ I, wronskian (profile μ) (profile ν) q ≠ 0 :=
  nonzero_of_analytic (analytic_wronskian μ ν)
    (by rw [wronskian_zero]; exact div_ne_zero (sub_ne_zero.mpr h.symm) (by norm_num)) ho hi

end DistanceCone

end Heat.Helmholtz.Witness
