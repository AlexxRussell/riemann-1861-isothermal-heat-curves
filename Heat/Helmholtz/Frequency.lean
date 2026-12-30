module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.PSeries

@[expose] public section

/-! Angular Fourier coefficients and absolute convergence for twice
continuously differentiable periodic sections, with period 2π. -/

noncomputable section
namespace Heat.Helmholtz.Cyl
open Set Filter MeasureTheory
open scoped Topology NNReal

abbrev period : ℝ := 2 * Real.pi

lemma period_pos : 0 < period := by unfold period; positivity

local instance : Fact (0 < period) := ⟨period_pos⟩

def wave (n : ℤ) (θ : ℝ) : ℂ := Complex.exp (Complex.I * n * θ)

def freq (f : ℝ → ℂ) (n : ℤ) := AddCircle.fourierCoeffOn period_pos f n

variable {f g h : ℝ → ℂ}

lemma wave_continuous (n : ℤ) : Continuous (wave n) := by unfold wave; fun_prop

lemma wave_eq (n : ℤ) (θ : ℝ) :
    AddCircle.fourier n (θ : AddCircle period) = wave n θ := by
  rw [AddCircle.fourier_coe_apply,wave]
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  congr 1
  push_cast [period]
  field_simp

lemma wave_norm (n : ℤ) (θ : ℝ) : ‖wave n θ‖ = 1 := by
  rw [← wave_eq,AddCircle.fourier_apply,Circle.norm_coe]

lemma freq_integral (f : ℝ → ℂ) (n : ℤ) :
    freq f n = (1 / period : ℝ) • ∫ θ in (0:ℝ)..period, wave (-n) θ * f θ := by
  rw [freq,AddCircle.fourierCoeffOn_eq_integral]
  simp only [AddCircle.fourier_coe_apply,sub_zero,smul_eq_mul]
  simp_rw [← wave_eq,AddCircle.fourier_coe_apply]

lemma freq_bound (f : ℝ → ℂ) :
    ∃ K : ℝ, ∀ n, ‖freq f n‖ ≤ K := by
  refine ⟨‖1 / period‖ * (∫ θ in (0:ℝ)..period, ‖f θ‖),fun n => ?_⟩
  rw [freq_integral,norm_smul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (intervalIntegral.norm_integral_le_integral_norm period_pos.le).trans
    (by simp only [norm_mul,wave_norm,one_mul,le_refl])

lemma freq_deriv (hf : Function.Periodic f period) (hg : Continuous g)
    (hd : ∀ θ, HasDerivAt f (g θ) θ) (n : ℤ) :
    freq g n = Complex.I * n * freq f n := by
  by_cases hn : n = 0
  · subst n
    have he : (∫ θ in (0:ℝ)..period, g θ) = f period - f 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hg.intervalIntegrable _ _)
    simp only [freq_integral,wave,neg_zero,Int.cast_zero,mul_zero,zero_mul,Complex.exp_zero,
      one_mul,he,hf.eq,sub_self,smul_zero]
  have hc : (n:ℂ) ≠ 0 := by exact_mod_cast hn
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [freq,freq,AddCircle.fourierCoeffOn_of_hasDerivAt period_pos hn
    (fun θ _ => hd θ) (hg.intervalIntegrable _ _),hf.eq,sub_self,mul_zero,zero_sub]
  simp only [period,Complex.ofReal_zero,sub_zero,Complex.ofReal_mul,Complex.ofReal_ofNat]
  field_simp [Complex.I_ne_zero]

lemma freq_second (hf : Function.Periodic f period) (hp : Function.Periodic g period)
    (hh : Continuous h) (hd : ∀ θ, HasDerivAt f (g θ) θ)
    (he : ∀ θ, HasDerivAt g (h θ) θ) (n : ℤ) :
    freq h n = -(n:ℂ)^2 * freq f n := by
  have hg := continuous_iff_continuousAt.mpr fun θ => (he θ).continuousAt
  rw [freq_deriv hp hh he,freq_deriv hf hg hd]
  linear_combination (n:ℂ)^2 * freq f n * Complex.I_sq

lemma freq_summable (hf : Function.Periodic f period) (hp : Function.Periodic g period)
    (hh : Continuous h) (hd : ∀ θ, HasDerivAt f (g θ) θ)
    (he : ∀ θ, HasDerivAt g (h θ) θ) : Summable (freq f) := by
  obtain ⟨K,hK⟩ := freq_bound h
  apply (((Real.summable_one_div_int_pow (p:=2)).mpr (by decide)).mul_left K).of_norm_bounded_eventually
  filter_upwards [eventually_cofinite_ne (0:ℤ)] with n hn
  have hz : (n:ℝ) ≠ 0 := by exact_mod_cast hn
  have hb := hK n
  rw [freq_second hf hp hh hd he,norm_mul,norm_neg,norm_pow,Complex.norm_intCast,sq_abs] at hb
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (sq_pos_of_ne_zero hz),mul_comm]
  exact hb

theorem reconstruct (hf : Function.Periodic f period) (hp : Function.Periodic g period)
    (hh : Continuous h) (hd : ∀ θ, HasDerivAt f (g θ) θ)
    (he : ∀ θ, HasDerivAt g (h θ) θ) (θ : ℝ) :
    HasSum (fun n => freq f n * wave n θ) (f θ) := by
  have hc := continuous_iff_continuousAt.mpr fun θ => (hd θ).continuousAt
  let F : C(AddCircle period, ℂ) := ⟨AddCircle.liftIoc period 0 f,
    AddCircle.liftIoc_continuous (by simpa only [zero_add] using hf.eq.symm) hc.continuousOn⟩
  have hl (θ : ℝ) : F θ = f θ := AddCircle.liftIoc_coe_apply_of_periodic hf 0 θ
  have heq : AddCircle.fourierCoeff F = freq f := by
    funext n
    rw [AddCircle.fourierCoeff_eq_intervalIntegral _ _ 0,freq_integral,zero_add]
    simp only [hl,wave_eq,smul_eq_mul]
  have hs : Summable (AddCircle.fourierCoeff F) := heq.symm ▸ freq_summable hf hp hh hd he
  have ht := AddCircle.hasSum_fourier_series_apply_of_summable hs (θ : AddCircle period)
  simpa only [heq,smul_eq_mul,hl,wave_eq] using ht

end Heat.Helmholtz.Cyl
