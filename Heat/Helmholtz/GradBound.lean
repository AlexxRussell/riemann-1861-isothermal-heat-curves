module

public import Heat.Helmholtz.Bandwidth

@[expose] public section

/-! On a chord through the evaluation point, the angular derivative at π/2
is the directional derivative up to sign. The elementary Fourier estimate
loses only a quadratic factor in the degree. -/

noncomputable section
namespace Heat.Helmholtz.Taylor
open Flows Real Matrix Set Filter MeasureTheory Cyl
open scoped Topology ContDiff

local instance : Fact (0 < period) := ⟨period_pos⟩

variable {f : ℝ → ℂ} {a : Scalar} {n : ℕ} {A : ℝ}

lemma coefficient_le (h : ∀ θ, ‖f θ‖ ≤ A) (k : ℤ) : ‖freq f k‖ ≤ A := by
  have hp := period_pos
  rw [freq_integral,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  have he : ‖∫ θ in (0:ℝ)..period, wave (-k) θ * f θ‖ ≤ A * |period-0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ =>
      by rw [norm_mul,wave_norm,one_mul]; exact h θ
  apply (mul_le_mul_of_nonneg_left he (show 0 ≤ (1:ℝ)/period by positivity)).trans
  rw [sub_zero,abs_of_pos hp]
  exact le_of_eq (by field_simp)

def window (n : ℕ) := Finset.Icc (-(n:ℤ)) (n:ℤ)

lemma window_mem {k : ℤ} : k ∈ window n ↔ k.natAbs ≤ n := by
  rw [window,Finset.mem_Icc]
  omega

lemma window_card (n : ℕ) : (window n).card = 2*n+1 := by
  rw [window,Int.card_Icc]
  omega

lemma finite_fourier (hp : Function.Periodic f period) (hc : Continuous f)
    (hf : ∀ k : ℤ, n < k.natAbs → freq f k = 0) (θ : ℝ) :
    f θ = ∑ k ∈ window n, freq f k * wave k θ := by
  let F : C(AddCircle period, ℂ) := ⟨AddCircle.liftIoc period 0 f,
    AddCircle.liftIoc_continuous (by simpa only [zero_add] using hp.eq.symm) hc.continuousOn⟩
  have hl (θ : ℝ) : F θ = f θ := AddCircle.liftIoc_coe_apply_of_periodic hp 0 θ
  have heq : AddCircle.fourierCoeff F = freq f := by
    funext k
    rw [AddCircle.fourierCoeff_eq_intervalIntegral _ _ 0,freq_integral,zero_add]
    simp only [hl,wave_eq,smul_eq_mul]
  have hz : ∀ k ∉ window n, freq f k = 0 :=
    fun k hk => hf k (lt_of_not_ge (mt window_mem.mpr hk))
  have hs : Summable (AddCircle.fourierCoeff F) :=
    heq.symm ▸ (hasSum_sum_of_ne_finset_zero hz).summable
  have ht := AddCircle.hasSum_fourier_series_apply_of_summable hs (θ : AddCircle period)
  simp only [heq,smul_eq_mul,wave_eq,hl] at ht
  exact ht.unique (hasSum_sum_of_ne_finset_zero fun k hk => by rw [hz k hk,zero_mul])

def cost (n : ℕ) : ℝ := (2*(n:ℝ)+1)*n

lemma cost_nonneg (n : ℕ) : 0 ≤ cost n := by unfold cost; positivity

lemma angular_estimate {g : ℝ → ℂ} (hp : Function.Periodic f period)
    (hg : Function.Periodic g period) (hc : Continuous g)
    (hd : ∀ θ, HasDerivAt f (g θ) θ)
    (hf : ∀ k : ℤ, n < k.natAbs → freq f k = 0)
    (hb : ∀ θ, ‖f θ‖ ≤ A) (θ : ℝ) : ‖g θ‖ ≤ cost n * A := by
  have hh (k : ℤ) (hk : n < k.natAbs) : freq g k = 0 := by
    rw [freq_deriv hp hc hd,hf k hk,mul_zero]
  rw [finite_fourier hg hc hh]
  have he (k : ℤ) (hk : k ∈ window n) : ‖freq g k * wave k θ‖ ≤ n * A := by
    rw [norm_mul,wave_norm,mul_one,freq_deriv hp hc hd,norm_mul,norm_mul,Complex.norm_I,
      one_mul,Complex.norm_intCast]
    have hn : |(k:ℝ)| ≤ n := by
      have hz : |k| ≤ (n:ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast window_mem.mp hk
      exact_mod_cast hz
    exact mul_le_mul hn (coefficient_le hb k) (norm_nonneg _) (by positivity)
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum he).trans
  simp only [Finset.sum_const,nsmul_eq_mul,window_card,cost,Nat.cast_add,Nat.cast_mul,
    Nat.cast_one,Nat.cast_ofNat,mul_assoc,le_refl]

lemma Band.direction (h : Band n a) (x u : Point)
    (hb : ∀ θ, ‖a (x+cos θ • u)‖ ≤ A) : ‖D u a x‖ ≤ cost n * A := by
  let g (θ : ℝ) : ℂ := ((-sin θ * D u a (x+cos θ • u) : ℝ) : ℂ)
  have hp : Function.Periodic (chord a x u) period := fun θ => by simp [chord,period]
  have hg : Function.Periodic g period := fun θ => by simp only [g,period,sin_add_two_pi,cos_add_two_pi]
  have hc : Continuous g := by
    have he := continuous_iff_continuousAt.mpr fun y => (anaD (h.analytic y) u).continuousAt
    exact Complex.continuous_ofReal.comp (continuous_sin.neg.mul
      (he.comp (continuous_const.add (continuous_cos.smul continuous_const))))
  have hd (θ : ℝ) : HasDerivAt (chord a x u) (g θ) θ := by
    have he := ((hasDerivAt_cos θ).smul_const u).const_add x
    have hy := (h.analytic (x+cos θ • u)).differentiableAt.hasFDerivAt.comp_hasDerivAt θ he
    apply hy.ofReal_comp.congr_deriv
    simp [g,D,smul_eq_mul]
  have hl := angular_estimate hp hg hc hd (h.zero x u)
    (fun θ => (Complex.norm_real _).le.trans (hb θ)) (π/2)
  simpa [g] using hl

lemma Band.fderiv_le {x : Point} {δ : ℝ} (h : Band n a) (hδ : 0 < δ)
    (hA : 0 ≤ A) (ha : ∀ y ∈ Metric.closedBall x δ, ‖a y‖ ≤ A) :
    ‖fderiv ℝ a x‖ ≤ cost n * A / δ := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm
    (div_nonneg (mul_nonneg (cost_nonneg _) hA) hδ.le)
  intro u hu
  have he : ∀ θ, ‖a (x+cos θ • (δ • u))‖ ≤ A := by
    intro θ
    apply ha
    rw [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,norm_smul,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hδ,hu,mul_one]
    exact mul_le_of_le_one_left hδ.le (abs_cos_le_one _)
  have hd := h.direction _ _ he
  rw [D_vec_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hδ,mul_comm] at hd
  exact (le_div_iff₀ hδ).mpr hd

lemma Band.hessian_le {x : Point} {δ : ℝ} (h : Band n a) (hδ : 0 < δ)
    (hA : 0 ≤ A) (ha : ∀ y ∈ Metric.closedBall x (δ+δ), ‖a y‖ ≤ A) :
    ‖fderiv ℝ (fderiv ℝ a) x‖ ≤ cost n * (cost n * A / δ) / δ := by
  have h₁ := div_nonneg (mul_nonneg (cost_nonneg n) hA) hδ.le
  have h₂ := div_nonneg (mul_nonneg (cost_nonneg n) h₁) hδ.le
  apply ContinuousLinearMap.opNorm_le_of_unit_norm h₂
  intro u hu
  apply ContinuousLinearMap.opNorm_le_of_unit_norm h₂
  intro v hv
  rw [← D_second u v (h.analytic _)]
  have he (y) (hy : y ∈ Metric.closedBall x δ) : ‖D v a y‖ ≤ cost n * A / δ := by
    have hsub : Metric.closedBall y δ ⊆ Metric.closedBall x (δ+δ) := by
      intro z hz
      exact (dist_triangle z y x).trans (add_le_add hz hy)
    have hd := h.fderiv_le hδ hA (fun _ hz => ha _ (hsub hz))
    exact ((fderiv ℝ a y).le_opNorm v).trans (by rw [hv,mul_one]; exact hd)
  have hd := (h.derivative v).fderiv_le hδ h₁ he
  exact ((fderiv ℝ (D v a) x).le_opNorm u).trans (by rw [hu,mul_one]; exact hd)

end Heat.Helmholtz.Taylor
