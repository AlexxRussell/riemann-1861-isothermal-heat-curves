module

public import Heat.Helmholtz.RadialSystem

@[expose] public section

/-! The regular Fourier mode at angular frequency n. The hypergeometric
normalization covers the ordinary, modified and zero-parameter Bessel equations
in a single formula. Its leading term is rⁿ / n!. -/

noncomputable section
namespace Heat.Helmholtz.Cyl
open Set Filter MeasureTheory
open scoped Topology NNReal

open Complex

def series (n : ℕ) (β : ℂ) (r : ℝ) : ℂ :=
  regularizedHGFun 0 {(n:ℂ)+1} (β * (r:ℂ)^2 / 4)

def regularBessel (n : ℕ) (β : ℂ) (r : ℝ) : ℂ :=
  (r:ℂ)^n * series n β r

def radialRate (n : ℕ) (β : ℂ) (r : ℝ) : ℂ :=
  n * regularBessel n β r + β / 2 * r * regularBessel (n+1) β r

def multiplier (n : ℕ) (β : ℂ) (r : ℝ) : ℂ := (n:ℂ)^2 + β * (r:ℂ)^2

lemma besselJ_link (n : ℕ) (k : ℂ) (r : ℝ) :
    besselJ (n:ℂ) (k*r) = (k/2)^n * regularBessel n (-(k^2)) r := by
  rw [besselJ,Complex.cpow_natCast,regularBessel,series,← mul_assoc,← mul_pow]
  congr 2 <;> ring

lemma series_zero (n : ℕ) (β : ℂ) : series n β 0 = (n.factorial:ℂ)⁻¹ := by
  simp [series,regularizedHGFunCoeff,Gamma_nat_eq_factorial]

lemma series_relation (n : ℕ) (β : ℂ) (r : ℝ) :
    series n β r = ((n:ℂ)+1) * series (n+1) β r +
      (β * (r:ℂ)^2 / 4) * series (n+2) β r := by
  simp only [series,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  rw [regularizedHGFun_zero_singleton_eq_mul_add_mul]
  ring_nf

lemma bessel_relation (n : ℕ) (β : ℂ) (r : ℝ) :
    (r:ℂ)^2 * regularBessel n β r = ((n:ℂ)+1) * r * regularBessel (n+1) β r +
      β/4 * (r:ℂ)^2 * regularBessel (n+2) β r := by
  simp only [regularBessel,pow_add]
  rw [series_relation n]
  ring

lemma d_series (n : ℕ) (β : ℂ) (r : ℝ) :
    HasDerivAt (series n β) (β / 2 * r * series (n+1) β r) r := by
  have hh (z : ℂ) : HasDerivAt (regularizedHGFun 0 {(n:ℂ)+1})
      (regularizedHGFun 0 {(n:ℂ)+1+1} z) z := by
    simpa using hasDerivAt_regularizedHGFun (a := 0) (b := {(n:ℂ)+1}) (z := z) (by simp)
  have hd := ((((hasDerivAt_id' (r:ℂ)).pow 2).const_mul β).div_const 4)
  apply ((hh _).comp _ hd).comp_ofReal.congr_deriv
  simp only [series,Nat.cast_add,Nat.cast_one,Pi.pow_apply,Nat.cast_ofNat]
  ring

lemma continuous_B (n : ℕ) (β : ℂ) : Continuous (regularBessel n β) :=
  (continuous_ofReal.pow n).mul (continuous_iff_continuousAt.mpr
    fun r => (d_series n β r).continuousAt)

lemma nonzero_B (n : ℕ) (β : ℂ) : ∀ᶠ r in 𝓝[>] 0, regularBessel n β r ≠ 0 := by
  have hn : series n β 0 ≠ 0 := by
    rw [series_zero]
    exact inv_ne_zero (by exact_mod_cast Nat.factorial_ne_zero n)
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds ((d_series n β 0).continuousAt.eventually_ne hn)] with r hr he
  exact mul_ne_zero (pow_ne_zero _ (ofReal_ne_zero.mpr (ne_of_gt hr))) he

lemma d_B (n : ℕ) (β : ℂ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (regularBessel n β) (radialRate n β r / (r:ℂ)) r := by
  have hn : (r:ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  apply ((((hasDerivAt_id' r).ofReal_comp).pow n).mul (d_series n β r)).congr_deriv
  rw [eq_div_iff hn]
  cases n <;> simp [radialRate,regularBessel,pow_succ] <;> ring

lemma d_rate (n : ℕ) (β : ℂ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (radialRate n β) (multiplier n β r * regularBessel n β r / (r:ℂ)) r := by
  have hn : (r:ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  have hd := ((hasDerivAt_id' r).ofReal_comp.const_mul (β/2)).mul (d_B (n+1) β hr)
  apply (((d_B n β hr).const_mul (n:ℂ)).add hd).congr_deriv
  simp only [multiplier,radialRate,ofReal_one,Nat.cast_add,Nat.cast_one]
  field_simp
  linear_combination -4 * β * bessel_relation n β r

theorem bessel_system (R : ℝ) (n : ℕ) (β : ℂ) :
    RadialSystem R (multiplier n β) (regularBessel n β) (radialRate n β) := by
  refine ⟨(continuous_B n β).continuousAt,?_,by cases n <;> simp [radialRate,regularBessel],fun _ h => d_B n β h.1,
    fun _ h => d_rate n β h.1⟩
  exact ((continuous_B n β).continuousAt.const_mul _).add
    ((continuous_ofReal.continuousAt.const_mul _).mul (continuous_B (n+1) β).continuousAt)

theorem regular_solution {R : ℝ} {n : ℕ} {β : ℂ} {F G : ℝ → ℂ}
    (hR : 0 < R) (p : RadialSystem R (multiplier n β) F G) :
    ∃ c : ℂ, ∀ r ∈ Ico 0 R, F r = c * regularBessel n β r :=
  p.proportional (bessel_system R n β) hR (by unfold multiplier; fun_prop) (nonzero_B n β)

end Heat.Helmholtz.Cyl
