module

public import Heat.Helmholtz.SolidHarmonicBessel
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

/-! Spherical `L²(S²)` inner product, orthogonality of homogeneous harmonic polynomials
of distinct degrees, and the spherical mean-value identity, proved directly via
elementary one-dimensional interval integrals in `(θ, φ) ∈ [0, π] × [0, 2π]`. -/

noncomputable section
namespace Heat.Helmholtz.SolidHarmonic
open Real Set Filter MeasureTheory BigOperators MvPolynomial
open scoped Topology ContDiff Matrix

/-- Unit sphere parametrization `ω(θ, φ) = (sin θ cos φ, sin θ sin φ, cos θ)`. -/
def spherePt (θ φ : ℝ) : Point :=
  ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ]

lemma spherePt_norm_sq (θ φ : ℝ) :
    spherePt θ φ 0 ^ 2 + spherePt θ φ 1 ^ 2 + spherePt θ φ 2 ^ 2 = 1 := by
  simp only [spherePt, Matrix.cons_val]
  nlinarith [Real.sin_sq_add_cos_sq φ, Real.sin_sq_add_cos_sq θ]

lemma spherePt_realize_r2 (θ φ : ℝ) : realize r2 (spherePt θ φ) = 1 := by
  rw [realize_r2]; exact spherePt_norm_sq θ φ

lemma continuous_spherePt : Continuous (Function.uncurry spherePt) := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp [Function.uncurry, spherePt] <;> fun_prop

/-- Surface integral over `S²` in spherical coordinates. -/
def sphereInt (f : Point → ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..Real.pi,
    (∫ φ in (0 : ℝ)..(2 * Real.pi), f (spherePt θ φ)) * Real.sin θ

/-- Squared `L²(S²)` norm. -/
def l2Sq (f : Point → ℝ) : ℝ := sphereInt (fun x => f x ^ 2)

/-- `L²(S²)` norm. -/
def l2Norm (f : Point → ℝ) : ℝ := √(l2Sq f)

lemma sphereInt_const (c : ℝ) : sphereInt (fun _ => c) = 4 * Real.pi * c := by
  unfold sphereInt
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero,
    intervalIntegral.integral_const_mul, integral_sin, Real.cos_zero, Real.cos_pi]
  ring

lemma sphereInt_nonneg {f : Point → ℝ} (hf : ∀ θ φ, 0 ≤ f (spherePt θ φ)) :
    0 ≤ sphereInt f := by
  refine intervalIntegral.integral_nonneg Real.pi_pos.le fun θ hθ => ?_
  refine mul_nonneg ?_ (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)
  exact intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun φ _ => hf θ φ

lemma l2Sq_nonneg (f : Point → ℝ) : 0 ≤ l2Sq f :=
  sphereInt_nonneg fun _ _ => sq_nonneg _

lemma l2Norm_nonneg (f : Point → ℝ) : 0 ≤ l2Norm f := Real.sqrt_nonneg _

lemma sphereInt_mono {f g : Point → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hle : ∀ θ φ, f (spherePt θ φ) ≤ g (spherePt θ φ)) :
    sphereInt f ≤ sphereInt g := by
  have hint (k : Point → ℝ) (hk : Continuous k) :
      Continuous (fun θ => (∫ φ in (0 : ℝ)..(2 * Real.pi), k (spherePt θ φ)) * Real.sin θ) := by
    refine Continuous.mul ?_ Real.continuous_sin
    have hcomp : Continuous (Function.uncurry fun θ φ => k (spherePt θ φ)) :=
      hk.comp continuous_spherePt
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcomp _ _
  refine intervalIntegral.integral_mono_on Real.pi_pos.le
    ((hint f hf).intervalIntegrable _ _) ((hint g hg).intervalIntegrable _ _) fun θ hθ => ?_
  refine mul_le_mul_of_nonneg_right ?_ (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)
  exact intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
    ((hf.comp (continuous_spherePt.comp (continuous_const.prodMk continuous_id))).intervalIntegrable _ _)
    ((hg.comp (continuous_spherePt.comp (continuous_const.prodMk continuous_id))).intervalIntegrable _ _)
    fun φ _ => hle θ φ

lemma l2Sq_le_of_bound {f : Point → ℝ} {M : ℝ} (hf : Continuous f) (hM : 0 ≤ M)
    (hb : ∀ θ φ, |f (spherePt θ φ)| ≤ M) :
    l2Sq f ≤ 4 * Real.pi * M ^ 2 := by
  rw [← sphereInt_const (M ^ 2)]
  refine sphereInt_mono (hf.pow 2) continuous_const fun θ φ => ?_
  have := hb θ φ
  exact sq_le_sq.mpr (by rwa [abs_of_nonneg hM])

lemma l2Norm_le_of_bound {f : Point → ℝ} {M : ℝ} (hf : Continuous f) (hM : 0 ≤ M)
    (hb : ∀ θ φ, |f (spherePt θ φ)| ≤ M) :
    l2Norm f ≤ √(4 * Real.pi) * M := by
  have h1 := l2Sq_le_of_bound hf hM hb
  unfold l2Norm
  calc
    √(l2Sq f) ≤ √(4 * Real.pi * M ^ 2) := Real.sqrt_le_sqrt h1
    _ = √(4 * Real.pi) * √(M ^ 2) := Real.sqrt_mul (by positivity) _
    _ = √(4 * Real.pi) * M := by rw [Real.sqrt_sq hM]

/-- Cauchy–Schwarz for `sphereInt`. -/
lemma sphereInt_cauchy_schwarz {f g : Point → ℝ} (hf : Continuous f) (hg : Continuous g) :
    sphereInt (fun x => f x * g x) ^ 2 ≤ l2Sq f * l2Sq g := by
  by_contra hlt
  push Not at hlt
  have hpos : 0 ≤ l2Sq f := l2Sq_nonneg f
  have hq (t : ℝ) : 0 ≤ l2Sq f * t ^ 2 + 2 * sphereInt (fun x => f x * g x) * t + l2Sq g := by
    have hnn : 0 ≤ sphereInt (fun x => (t * f x + g x) ^ 2) := sphereInt_nonneg fun _ _ => sq_nonneg _
    have hlin : sphereInt (fun x => (t * f x + g x) ^ 2) =
        l2Sq f * t ^ 2 + 2 * sphereInt (fun x => f x * g x) * t + l2Sq g := by
      have hint (k : Point → ℝ) (hk : Continuous k) :
          IntervalIntegrable (fun θ => (∫ φ in (0 : ℝ)..(2 * Real.pi), k (spherePt θ φ)) * Real.sin θ)
            volume 0 Real.pi := by
        refine (Continuous.mul ?_ Real.continuous_sin).intervalIntegrable _ _
        exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun θ φ => k (spherePt θ φ)) (hk.comp continuous_spherePt) _ _
      have hiφ (k : Point → ℝ) (hk : Continuous k) (θ : ℝ) :
          IntervalIntegrable (fun φ => k (spherePt θ φ)) volume 0 (2 * Real.pi) :=
        (hk.comp (continuous_spherePt.comp (continuous_const.prodMk continuous_id))).intervalIntegrable _ _
      unfold l2Sq sphereInt
      have hsplit : ∀ θ,
          (∫ φ in (0 : ℝ)..(2 * Real.pi), (t * f (spherePt θ φ) + g (spherePt θ φ)) ^ 2) * Real.sin θ =
          t ^ 2 * ((∫ φ in (0 : ℝ)..(2 * Real.pi), f (spherePt θ φ) ^ 2) * Real.sin θ) +
          (2 * t) * ((∫ φ in (0 : ℝ)..(2 * Real.pi), f (spherePt θ φ) * g (spherePt θ φ)) * Real.sin θ) +
          (∫ φ in (0 : ℝ)..(2 * Real.pi), g (spherePt θ φ) ^ 2) * Real.sin θ := by
        intro θ
        have heq : (fun φ => (t * f (spherePt θ φ) + g (spherePt θ φ)) ^ 2) =
            fun φ => t ^ 2 * f (spherePt θ φ) ^ 2 + (2 * t) * (f (spherePt θ φ) * g (spherePt θ φ)) +
              g (spherePt θ φ) ^ 2 := by funext φ; ring
        rw [heq]
        have hi1 : IntervalIntegrable (fun φ => t ^ 2 * f (spherePt θ φ) ^ 2) volume 0 (2 * Real.pi) :=
          (hiφ _ (hf.pow 2) θ).const_mul _
        have hi2 : IntervalIntegrable (fun φ => (2 * t) * (f (spherePt θ φ) * g (spherePt θ φ))) volume 0 (2 * Real.pi) :=
          (hiφ _ (hf.mul hg) θ).const_mul _
        have hi3 : IntervalIntegrable (fun φ => g (spherePt θ φ) ^ 2) volume 0 (2 * Real.pi) :=
          hiφ _ (hg.pow 2) θ
        rw [intervalIntegral.integral_add (hi1.add hi2) hi3,
          intervalIntegral.integral_add hi1 hi2,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        ring
      simp_rw [hsplit]
      have hI1 : IntervalIntegrable (fun θ => t ^ 2 * ((∫ φ in (0 : ℝ)..(2 * Real.pi), f (spherePt θ φ) ^ 2) * Real.sin θ)) volume 0 Real.pi :=
        (hint _ (hf.pow 2)).const_mul _
      have hI2 : IntervalIntegrable (fun θ => (2 * t) * ((∫ φ in (0 : ℝ)..(2 * Real.pi), f (spherePt θ φ) * g (spherePt θ φ)) * Real.sin θ)) volume 0 Real.pi :=
        (hint _ (hf.mul hg)).const_mul _
      have hI3 : IntervalIntegrable (fun θ => (∫ φ in (0 : ℝ)..(2 * Real.pi), g (spherePt θ φ) ^ 2) * Real.sin θ) volume 0 Real.pi :=
        hint _ (hg.pow 2)
      rw [intervalIntegral.integral_add (hI1.add hI2) hI3,
        intervalIntegral.integral_add hI1 hI2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      ring
    linarith
  by_cases hf0 : l2Sq f = 0
  · have hcross : sphereInt (fun x => f x * g x) ≠ 0 := fun hz => by
      rw [hz, hf0] at hlt; norm_num at hlt
    have := hq (-(l2Sq g + 1) / (2 * sphereInt (fun x => f x * g x)))
    rw [hf0, zero_mul, zero_add] at this
    have hc : 2 * sphereInt (fun x => f x * g x) *
        (-(l2Sq g + 1) / (2 * sphereInt (fun x => f x * g x))) = -(l2Sq g + 1) := by
      field_simp [hcross]
    linarith
  · have hfp : 0 < l2Sq f := lt_of_le_of_ne hpos (Ne.symm hf0)
    have := hq (-sphereInt (fun x => f x * g x) / l2Sq f)
    have hc : l2Sq f * (-sphereInt (fun x => f x * g x) / l2Sq f) ^ 2 +
        2 * sphereInt (fun x => f x * g x) * (-sphereInt (fun x => f x * g x) / l2Sq f) + l2Sq g =
        (l2Sq f * l2Sq g - sphereInt (fun x => f x * g x) ^ 2) / l2Sq f := by
      field_simp [hfp.ne']; ring
    rw [hc] at this
    have hnn := (div_nonneg_iff.mp this).resolve_right (fun h => by linarith)
    linarith

lemma sphereInt_add {f g : Point → ℝ} (hf : Continuous f) (hg : Continuous g) :
    sphereInt (fun x => f x + g x) = sphereInt f + sphereInt g := by
  have hint (k : Point → ℝ) (hk : Continuous k) :
      IntervalIntegrable (fun θ => (∫ φ in (0 : ℝ)..(2 * Real.pi), k (spherePt θ φ)) * Real.sin θ)
        volume 0 Real.pi := by
    refine (Continuous.mul ?_ Real.continuous_sin).intervalIntegrable _ _
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun θ φ => k (spherePt θ φ)) (hk.comp continuous_spherePt) _ _
  have hiφ (k : Point → ℝ) (hk : Continuous k) (θ : ℝ) :
      IntervalIntegrable (fun φ => k (spherePt θ φ)) volume 0 (2 * Real.pi) :=
    (hk.comp (continuous_spherePt.comp (continuous_const.prodMk continuous_id))).intervalIntegrable _ _
  unfold sphereInt
  have hθ (θ : ℝ) :
      (∫ φ in (0 : ℝ)..(2 * Real.pi), f (spherePt θ φ) + g (spherePt θ φ)) * Real.sin θ =
      (∫ φ in (0 : ℝ)..(2 * Real.pi), f (spherePt θ φ)) * Real.sin θ +
      (∫ φ in (0 : ℝ)..(2 * Real.pi), g (spherePt θ φ)) * Real.sin θ := by
    rw [intervalIntegral.integral_add (hiφ f hf θ) (hiφ g hg θ)]; ring
  simp_rw [hθ]
  exact intervalIntegral.integral_add (hint f hf) (hint g hg)

lemma sphereInt_const_mul (c : ℝ) (f : Point → ℝ) :
    sphereInt (fun x => c * f x) = c * sphereInt f := by
  unfold sphereInt
  simp_rw [intervalIntegral.integral_const_mul, mul_assoc]
  exact intervalIntegral.integral_const_mul c _

private lemma cont_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Point → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (continuous_const : Continuous fun _ : Point => (0 : ℝ))
  | insert b s hb ihs =>
    have heq : (fun x => ∑ i ∈ insert b s, f i x) = fun x => f b x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert hb
    rw [heq]
    exact (hf b (Finset.mem_insert_self b s)).add
      (ihs fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma sphereInt_sum {ι : Type*} (s : Finset ι) (f : ι → Point → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    sphereInt (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, sphereInt (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [sphereInt]
  | insert a s ha ih =>
    have h1 : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    have h2 : Continuous (fun x => ∑ i ∈ s, f i x) :=
      cont_finset_sum s f fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [sphereInt_add h1 h2, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-! Spherical Laplacian identity for polynomials on `ℝ³`. -/

private def sPt (x : Point) (ρ θ φ : ℝ) : Point := x + ρ • spherePt θ φ

private def eR (θ φ : ℝ) : Point := spherePt θ φ
private def eT (θ φ : ℝ) : Point :=
  ![Real.cos θ * Real.cos φ, Real.cos θ * Real.sin φ, -Real.sin θ]
private def eP (φ : ℝ) : Point := ![-Real.sin φ, Real.cos φ, 0]

private lemma d_sPt_r (x : Point) (ρ θ φ : ℝ) :
    ∀ i : Fin 3, HasDerivAt (fun r => sPt x r θ φ i) (eR θ φ i) ρ := fun i => by
  simp only [sPt, Pi.add_apply, Pi.smul_apply, smul_eq_mul, eR]
  simpa using (hasDerivAt_id' ρ).mul_const (spherePt θ φ i) |>.const_add (x i)

private lemma d_sPt_t (x : Point) (ρ θ φ : ℝ) :
    ∀ i : Fin 3, HasDerivAt (fun t => sPt x ρ t φ i) (ρ * eT θ φ i) θ := fun i => by
  fin_cases i <;> simp only [sPt, spherePt, eT, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  · simpa [mul_assoc, mul_left_comm] using
      (((Real.hasDerivAt_sin θ).mul_const (Real.cos φ)).const_mul ρ).const_add (x 0)
  · simpa [mul_assoc, mul_left_comm] using
      (((Real.hasDerivAt_sin θ).mul_const (Real.sin φ)).const_mul ρ).const_add (x 1)
  · simpa [mul_neg] using ((Real.hasDerivAt_cos θ).const_mul ρ).const_add (x 2)

private lemma d_sPt_p (x : Point) (ρ θ φ : ℝ) :
    ∀ i : Fin 3, HasDerivAt (fun u => sPt x ρ θ u i) (ρ * Real.sin θ * eP φ i) φ := fun i => by
  fin_cases i <;> simp only [sPt, spherePt, eP, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  · simpa [mul_assoc, mul_neg] using
      (((Real.hasDerivAt_cos φ).const_mul (Real.sin θ)).const_mul ρ).const_add (x 0)
  · simpa [mul_assoc] using
      (((Real.hasDerivAt_sin φ).const_mul (Real.sin θ)).const_mul ρ).const_add (x 1)
  · simpa using hasDerivAt_const φ (x 2 + ρ * Real.cos θ)

private lemma poly_chain (p : Poly) (γ : ℝ → Point) (v : Point) (t : ℝ)
    (hγ : ∀ i : Fin 3, HasDerivAt (fun u => γ u i) (v i) t) :
    HasDerivAt (fun u => realize p (γ u))
      (∑ i : Fin 3, realize (pderiv i p) (γ t) * v i) t := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simpa [realize] using hasDerivAt_const t c
  | add p q hp hq =>
    have h := hp.add hq
    refine (h.congr_deriv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun u => by simp [realize])
    simp only [map_add, realize, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    have h := hp.mul (hγ j)
    refine (h.congr_deriv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun u => by simp [realize])
    simp only [pderiv_mul, map_add, realize, add_mul, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      change (eval (γ t)) (pderiv i p) * v i * γ t j =
        (eval (γ t)) (pderiv i p * X j) * v i
      rw [map_mul, eval_X]; ring
    · rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hne; simp [pderiv_X_of_ne hne.symm]
      · intro hnot; exact absurd (Finset.mem_univ j) hnot

private lemma poly_deriv2 (p : Poly) (γ : ℝ → Point) (v w : ℝ → Point) (t : ℝ)
    (hγ : ∀ i : Fin 3, HasDerivAt (fun u => γ u i) (v t i) t)
    (hv : ∀ i : Fin 3, HasDerivAt (fun u => v u i) (w t i) t) :
    HasDerivAt (fun u => ∑ i : Fin 3, realize (pderiv i p) (γ u) * v u i)
      ((∑ i : Fin 3, ∑ j : Fin 3, realize (pderiv j (pderiv i p)) (γ t) * v t j * v t i) +
       ∑ i : Fin 3, realize (pderiv i p) (γ t) * w t i) t := by
  have hterm (i : Fin 3) : HasDerivAt (fun u => realize (pderiv i p) (γ u) * v u i)
      ((∑ j : Fin 3, realize (pderiv j (pderiv i p)) (γ t) * v t j) * v t i +
       realize (pderiv i p) (γ t) * w t i) t :=
    (poly_chain (pderiv i p) γ (v t) t hγ).mul (hv i)
  have hsum := HasDerivAt.sum fun i (_ : i ∈ (Finset.univ : Finset (Fin 3))) => hterm i
  refine hsum.congr_deriv ?_
  rw [Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_mul ..

/-- Exact pointwise spherical Laplacian identity for any polynomial `p : Poly`:
`sin θ * ∂_r(r² ∂_r p) + ∂_θ(sin θ ∂_θ p) + (1/sin θ) ∂_φ² p = r² sin θ * Δp`. -/
private lemma spherical_lap_poly (p : Poly) (x : Point) (ρ θ φ : ℝ) (hsin : Real.sin θ ≠ 0) :
    let ur := ∑ i : Fin 3, realize (pderiv i p) (sPt x ρ θ φ) * eR θ φ i
    let ut := ∑ i : Fin 3, realize (pderiv i p) (sPt x ρ θ φ) * (ρ * eT θ φ i)
    let _up := ∑ i : Fin 3, realize (pderiv i p) (sPt x ρ θ φ) * (ρ * Real.sin θ * eP φ i)
    let urr := ∑ i : Fin 3, ∑ j : Fin 3, realize (pderiv j (pderiv i p)) (sPt x ρ θ φ) * eR θ φ j * eR θ φ i
    let utt := (∑ i : Fin 3, ∑ j : Fin 3, realize (pderiv j (pderiv i p)) (sPt x ρ θ φ) * (ρ * eT θ φ j) * (ρ * eT θ φ i)) +
               ∑ i : Fin 3, realize (pderiv i p) (sPt x ρ θ φ) * (-ρ * eR θ φ i)
    let upp := (∑ i : Fin 3, ∑ j : Fin 3, realize (pderiv j (pderiv i p)) (sPt x ρ θ φ) * (ρ * Real.sin θ * eP φ j) * (ρ * Real.sin θ * eP φ i)) +
               ∑ i : Fin 3, realize (pderiv i p) (sPt x ρ θ φ) * (-ρ * Real.sin θ * ![Real.cos φ, Real.sin φ, 0] i)
    Real.sin θ * (2 * ρ * ur + ρ ^ 2 * urr) + (Real.cos θ * ut + Real.sin θ * utt) +
      (1 / Real.sin θ) * upp = ρ ^ 2 * Real.sin θ * realize (lap p) (sPt x ρ θ φ) := by
  intro ur ut _up urr utt upp
  have hsym (i j : Fin 3) : pderiv j (pderiv i p) = pderiv i (pderiv j p) := by
    exact MvPolynomial.pderiv_comm j i p
  simp only [Fin.sum_univ_three, ur, ut, urr, utt, upp, lap, realize, map_add,
    hsym 1 0, hsym 2 0, hsym 2 1]
  simp only [eR, eT, eP, spherePt, Matrix.cons_val]
  field_simp [hsin]
  have hcT : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  have hcP : Real.cos φ ^ 2 = 1 - Real.sin φ ^ 2 := by linarith [Real.sin_sq_add_cos_sq φ]
  ring_nf
  simp only [hcT, hcP]
  ring

/-! Shorthand radial/angular derivatives of a polynomial along `sPt x ρ θ φ`. -/

private def pR (p : Poly) (x : Point) (ρ θ φ : ℝ) : ℝ :=
  ∑ i : Fin 3, realize (pderiv i p) (sPt x ρ θ φ) * eR θ φ i
private def pT (p : Poly) (x : Point) (ρ θ φ : ℝ) : ℝ :=
  ∑ i : Fin 3, realize (pderiv i p) (sPt x ρ θ φ) * (ρ * eT θ φ i)
private def pP (p : Poly) (x : Point) (ρ θ φ : ℝ) : ℝ :=
  ∑ i : Fin 3, realize (pderiv i p) (sPt x ρ θ φ) * (ρ * Real.sin θ * eP φ i)
private def pRR (p : Poly) (x : Point) (ρ θ φ : ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, realize (pderiv j (pderiv i p)) (sPt x ρ θ φ) * eR θ φ j * eR θ φ i
private def pTT (p : Poly) (x : Point) (ρ θ φ : ℝ) : ℝ :=
  (∑ i : Fin 3, ∑ j : Fin 3,
    realize (pderiv j (pderiv i p)) (sPt x ρ θ φ) * (ρ * eT θ φ j) * (ρ * eT θ φ i)) +
  ∑ i : Fin 3, realize (pderiv i p) (sPt x ρ θ φ) * (-ρ * eR θ φ i)
private def pPP (p : Poly) (x : Point) (ρ θ φ : ℝ) : ℝ :=
  (∑ i : Fin 3, ∑ j : Fin 3,
    realize (pderiv j (pderiv i p)) (sPt x ρ θ φ) * (ρ * Real.sin θ * eP φ j) *
      (ρ * Real.sin θ * eP φ i)) +
  ∑ i : Fin 3, realize (pderiv i p) (sPt x ρ θ φ) *
    (-ρ * Real.sin θ * ![Real.cos φ, Real.sin φ, 0] i)

private lemma hasDerivAt_p_r (p : Poly) (x : Point) (ρ θ φ : ℝ) :
    HasDerivAt (fun r => realize p (sPt x r θ φ)) (pR p x ρ θ φ) ρ :=
  poly_chain p (fun r => sPt x r θ φ) (eR θ φ) ρ (d_sPt_r x ρ θ φ)

private lemma hasDerivAt_p_t (p : Poly) (x : Point) (ρ θ φ : ℝ) :
    HasDerivAt (fun t => realize p (sPt x ρ t φ)) (pT p x ρ θ φ) θ :=
  poly_chain p (fun t => sPt x ρ t φ) (fun i => ρ * eT θ φ i) θ (d_sPt_t x ρ θ φ)

private lemma hasDerivAt_p_p (p : Poly) (x : Point) (ρ θ φ : ℝ) :
    HasDerivAt (fun u => realize p (sPt x ρ θ u)) (pP p x ρ θ φ) φ :=
  poly_chain p (fun u => sPt x ρ θ u) (fun i => ρ * Real.sin θ * eP φ i) φ (d_sPt_p x ρ θ φ)

private lemma hasDerivAt_pT_t (p : Poly) (x : Point) (ρ θ φ : ℝ) :
    HasDerivAt (fun t => pT p x ρ t φ) (pTT p x ρ θ φ) θ := by
  refine poly_deriv2 p (fun t => sPt x ρ t φ) (fun t i => ρ * eT t φ i)
    (fun t i => -ρ * eR t φ i) θ (d_sPt_t x ρ θ φ) fun i => ?_
  fin_cases i <;> simp only [eT, eR, spherePt]
  · simpa [mul_neg, mul_assoc, mul_left_comm] using
      (((Real.hasDerivAt_cos θ).mul_const (Real.cos φ)).const_mul ρ)
  · simpa [mul_neg, mul_assoc, mul_left_comm] using
      (((Real.hasDerivAt_cos θ).mul_const (Real.sin φ)).const_mul ρ)
  · simpa [mul_neg] using ((Real.hasDerivAt_sin θ).neg.const_mul ρ)

private lemma hasDerivAt_pP_p (p : Poly) (x : Point) (ρ θ φ : ℝ) :
    HasDerivAt (fun u => pP p x ρ θ u) (pPP p x ρ θ φ) φ := by
  refine poly_deriv2 p (fun u => sPt x ρ θ u) (fun u i => ρ * Real.sin θ * eP u i)
    (fun u i => -ρ * Real.sin θ * ![Real.cos u, Real.sin u, 0] i) φ (d_sPt_p x ρ θ φ) fun i => ?_
  fin_cases i <;> simp only [eP]
  · simpa [mul_neg] using ((Real.hasDerivAt_sin φ).neg.const_mul (ρ * Real.sin θ))
  · simpa [mul_neg] using ((Real.hasDerivAt_cos φ).const_mul (ρ * Real.sin θ))
  · simpa using hasDerivAt_const φ (0 : ℝ)

private lemma hasDerivAt_pR_r (p : Poly) (x : Point) (ρ θ φ : ℝ) :
    HasDerivAt (fun r => pR p x r θ φ) (pRR p x ρ θ φ) ρ := by
  have h := poly_deriv2 p (fun r => sPt x r θ φ) (fun _ i => eR θ φ i)
    (fun _ _ => 0) ρ (d_sPt_r x ρ θ φ) (fun i => hasDerivAt_const ρ (eR θ φ i))
  simpa [pR, pRR] using h

private lemma cont_sum3 {α : Type*} [TopologicalSpace α] {f : Fin 3 → α → ℝ}
    (hf : ∀ i, Continuous (f i)) : Continuous (fun x => ∑ i : Fin 3, f i x) := by
  have heq : (fun x => ∑ i : Fin 3, f i x) = fun x => f 0 x + f 1 x + f 2 x :=
    funext fun x => Fin.sum_univ_three (fun i => f i x)
  rw [heq]
  exact ((hf 0).add (hf 1)).add (hf 2)

lemma cont_realize (p : Poly) : Continuous (realize p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have heq : realize (C c) = fun _ : Point => c := by funext x; simp [realize]
    rw [heq]; exact continuous_const
  | add p q hp hq =>
    have : realize (p + q) = fun x => realize p x + realize q x := by funext x; simp [realize]
    rw [this]; exact hp.add hq
  | mul_X p i hp =>
    have : realize (p * X i) = fun x => realize p x * x i := by funext x; simp [realize]
    rw [this]; exact hp.mul (continuous_apply i)

private lemma cont_sPt_of {α : Type*} [TopologicalSpace α] (x : Point)
    {r t u : α → ℝ} (hr : Continuous r) (ht : Continuous t) (hu : Continuous u) :
    Continuous (fun a => sPt x (r a) (t a) (u a)) := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact (continuous_const : Continuous fun _ : α => x 0).add
      (hr.mul ((Real.continuous_sin.comp ht).mul (Real.continuous_cos.comp hu)))
  · exact (continuous_const : Continuous fun _ : α => x 1).add
      (hr.mul ((Real.continuous_sin.comp ht).mul (Real.continuous_sin.comp hu)))
  · exact (continuous_const : Continuous fun _ : α => x 2).add
      (hr.mul (Real.continuous_cos.comp ht))

private lemma cont_eR_of {α : Type*} [TopologicalSpace α]
    {t u : α → ℝ} (ht : Continuous t) (hu : Continuous u) (i : Fin 3) :
    Continuous (fun a => eR (t a) (u a) i) := by
  fin_cases i
  · exact (Real.continuous_sin.comp ht).mul (Real.continuous_cos.comp hu)
  · exact (Real.continuous_sin.comp ht).mul (Real.continuous_sin.comp hu)
  · exact Real.continuous_cos.comp ht

private lemma cont_eT_of {α : Type*} [TopologicalSpace α]
    {t u : α → ℝ} (ht : Continuous t) (hu : Continuous u) (i : Fin 3) :
    Continuous (fun a => eT (t a) (u a) i) := by
  fin_cases i
  · exact (Real.continuous_cos.comp ht).mul (Real.continuous_cos.comp hu)
  · exact (Real.continuous_cos.comp ht).mul (Real.continuous_sin.comp hu)
  · exact (Real.continuous_sin.comp ht).neg

private lemma cont_eP_of {α : Type*} [TopologicalSpace α]
    {u : α → ℝ} (hu : Continuous u) (i : Fin 3) :
    Continuous (fun a => eP (u a) i) := by
  fin_cases i
  · exact (Real.continuous_sin.comp hu).neg
  · exact Real.continuous_cos.comp hu
  · exact continuous_const

private lemma cont_pR_of {α : Type*} [TopologicalSpace α] (p : Poly) (x : Point)
    {r t u : α → ℝ} (hr : Continuous r) (ht : Continuous t) (hu : Continuous u) :
    Continuous (fun a => pR p x (r a) (t a) (u a)) :=
  cont_sum3 fun i =>
    ((cont_realize (pderiv i p)).comp (cont_sPt_of x hr ht hu)).mul (cont_eR_of ht hu i)

private lemma cont_pRR_of {α : Type*} [TopologicalSpace α] (p : Poly) (x : Point)
    {r t u : α → ℝ} (hr : Continuous r) (ht : Continuous t) (hu : Continuous u) :
    Continuous (fun a => pRR p x (r a) (t a) (u a)) :=
  cont_sum3 fun i => cont_sum3 fun j =>
    (((cont_realize (pderiv j (pderiv i p))).comp (cont_sPt_of x hr ht hu)).mul
      (cont_eR_of ht hu j)).mul (cont_eR_of ht hu i)

private lemma cont_pT_of {α : Type*} [TopologicalSpace α] (p : Poly) (x : Point)
    {r t u : α → ℝ} (hr : Continuous r) (ht : Continuous t) (hu : Continuous u) :
    Continuous (fun a => pT p x (r a) (t a) (u a)) :=
  cont_sum3 fun i =>
    ((cont_realize (pderiv i p)).comp (cont_sPt_of x hr ht hu)).mul (hr.mul (cont_eT_of ht hu i))

private lemma cont_pTT_of {α : Type*} [TopologicalSpace α] (p : Poly) (x : Point)
    {r t u : α → ℝ} (hr : Continuous r) (ht : Continuous t) (hu : Continuous u) :
    Continuous (fun a => pTT p x (r a) (t a) (u a)) := by
  refine Continuous.add ?_ ?_
  · refine cont_sum3 fun i => cont_sum3 fun j => ?_
    exact (((cont_realize (pderiv j (pderiv i p))).comp (cont_sPt_of x hr ht hu)).mul
      (hr.mul (cont_eT_of ht hu j))).mul (hr.mul (cont_eT_of ht hu i))
  · refine cont_sum3 fun i => ?_
    exact ((cont_realize (pderiv i p)).comp (cont_sPt_of x hr ht hu)).mul
      (hr.neg.mul (cont_eR_of ht hu i))

private lemma cont_pPP_of {α : Type*} [TopologicalSpace α] (p : Poly) (x : Point)
    {r t u : α → ℝ} (hr : Continuous r) (ht : Continuous t) (hu : Continuous u) :
    Continuous (fun a => pPP p x (r a) (t a) (u a)) := by
  have htrig (i : Fin 3) : Continuous (fun a => (![Real.cos (u a), Real.sin (u a), 0] : Point) i) := by
    fin_cases i
    · exact Real.continuous_cos.comp hu
    · exact Real.continuous_sin.comp hu
    · exact continuous_const
  refine Continuous.add ?_ ?_
  · refine cont_sum3 fun i => cont_sum3 fun j => ?_
    exact (((cont_realize (pderiv j (pderiv i p))).comp (cont_sPt_of x hr ht hu)).mul
      ((hr.mul (Real.continuous_sin.comp ht)).mul (cont_eP_of hu j))).mul
      ((hr.mul (Real.continuous_sin.comp ht)).mul (cont_eP_of hu i))
  · refine cont_sum3 fun i => ?_
    exact ((cont_realize (pderiv i p)).comp (cont_sPt_of x hr ht hu)).mul
      ((hr.neg.mul (Real.continuous_sin.comp ht)).mul (htrig i))

private lemma sPt_periodic (x : Point) (ρ θ : ℝ) : sPt x ρ θ (2 * Real.pi) = sPt x ρ θ 0 := by
  funext i; fin_cases i <;> simp [sPt, spherePt, Real.cos_two_pi, Real.sin_two_pi]

private lemma phi_green_zero (p q : Poly) (x : Point) (ρ θ : ℝ) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi),
      (realize q (sPt x ρ θ φ) * pPP p x ρ θ φ - realize p (sPt x ρ θ φ) * pPP q x ρ θ φ) = 0 := by
  let F : ℝ → ℝ := fun φ =>
    realize q (sPt x ρ θ φ) * pP p x ρ θ φ - realize p (sPt x ρ θ φ) * pP q x ρ θ φ
  have hd (φ : ℝ) : HasDerivAt F
      (realize q (sPt x ρ θ φ) * pPP p x ρ θ φ - realize p (sPt x ρ θ φ) * pPP q x ρ θ φ) φ := by
    have h1 := (hasDerivAt_p_p q x ρ θ φ).mul (hasDerivAt_pP_p p x ρ θ φ)
    have h2 := (hasDerivAt_p_p p x ρ θ φ).mul (hasDerivAt_pP_p q x ρ θ φ)
    exact (h1.sub h2).congr_deriv (by ring)
  have hcont : Continuous (fun φ =>
      realize q (sPt x ρ θ φ) * pPP p x ρ θ φ - realize p (sPt x ρ θ φ) * pPP q x ρ θ φ) :=
    (((cont_realize q).comp (cont_sPt_of x continuous_const continuous_const continuous_id)).mul
      (cont_pPP_of p x continuous_const continuous_const continuous_id)).sub
    (((cont_realize p).comp (cont_sPt_of x continuous_const continuous_const continuous_id)).mul
      (cont_pPP_of q x continuous_const continuous_const continuous_id))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun φ _ => hd φ)
    (hcont.intervalIntegrable _ _)]
  simp only [F, pP, eP, sPt_periodic, Real.sin_two_pi, Real.sin_zero, Real.cos_two_pi, Real.cos_zero]
  ring

private lemma deriv_param_int {f f' : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f))
    (hf' : Continuous (Function.uncurry f')) (hd : ∀ t φ, HasDerivAt (fun u => f u φ) (f' t φ) t)
    (t : ℝ) :
    HasDerivAt (fun u => ∫ φ in (0 : ℝ)..(2 * Real.pi), f u φ)
      (∫ φ in (0 : ℝ)..(2 * Real.pi), f' t φ) t := by
  have hK : IsCompact (Metric.closedBall t 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) :=
    (isCompact_closedBall t 1).prod isCompact_Icc
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hf'.continuousOn
  have hbound : ∀ᶠ u in 𝓝 t, ∀ᵐ φ ∂volume, φ ∈ uIoc (0 : ℝ) (2 * Real.pi) → ‖f' u φ‖ ≤ M := by
    filter_upwards [Metric.closedBall_mem_nhds t one_pos] with u hu
    refine Eventually.of_forall fun φ hφ => ?_
    rw [uIoc_of_le (by linarith [Real.pi_pos])] at hφ
    exact hM (u, φ) ⟨hu, Ioc_subset_Icc_self hφ⟩
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.closedBall_mem_nhds t one_pos)
    (Eventually.of_forall fun u =>
      (hf.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ((hf.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
    (hf'.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (Eventually.of_forall fun φ hφ u hu => by
      rw [uIoc_of_le (by linarith [Real.pi_pos])] at hφ
      exact hM (u, φ) ⟨hu, Ioc_subset_Icc_self hφ⟩)
    intervalIntegrable_const
    (Eventually.of_forall fun φ _ u _ => hd u φ)).2

/-- Core Green identity on `S²`: the difference of the spherical Laplacians integrates to `0`. -/
private lemma green_sphere_zero (p q : Poly) (x : Point) (ρ : ℝ) :
    ∫ θ in (0 : ℝ)..Real.pi,
      (∫ φ in (0 : ℝ)..(2 * Real.pi),
        (realize q (sPt x ρ θ φ) * (ρ ^ 2 * realize (lap p) (sPt x ρ θ φ) -
            (2 * ρ * pR p x ρ θ φ + ρ ^ 2 * pRR p x ρ θ φ)) -
         realize p (sPt x ρ θ φ) * (ρ ^ 2 * realize (lap q) (sPt x ρ θ φ) -
            (2 * ρ * pR q x ρ θ φ + ρ ^ 2 * pRR q x ρ θ φ)))) * Real.sin θ = 0 := by
  let g : ℝ → ℝ → ℝ := fun θ φ =>
    realize q (sPt x ρ θ φ) * pT p x ρ θ φ - realize p (sPt x ρ θ φ) * pT q x ρ θ φ
  let g' : ℝ → ℝ → ℝ := fun θ φ =>
    realize q (sPt x ρ θ φ) * pTT p x ρ θ φ - realize p (sPt x ρ θ φ) * pTT q x ρ θ φ
  have hgc : Continuous (Function.uncurry g) :=
    (((cont_realize q).comp (cont_sPt_of x continuous_const continuous_fst continuous_snd)).mul
      (cont_pT_of p x continuous_const continuous_fst continuous_snd)).sub
    (((cont_realize p).comp (cont_sPt_of x continuous_const continuous_fst continuous_snd)).mul
      (cont_pT_of q x continuous_const continuous_fst continuous_snd))
  have hg'c : Continuous (Function.uncurry g') :=
    (((cont_realize q).comp (cont_sPt_of x continuous_const continuous_fst continuous_snd)).mul
      (cont_pTT_of p x continuous_const continuous_fst continuous_snd)).sub
    (((cont_realize p).comp (cont_sPt_of x continuous_const continuous_fst continuous_snd)).mul
      (cont_pTT_of q x continuous_const continuous_fst continuous_snd))
  let F : ℝ → ℝ := fun θ => Real.sin θ * ∫ φ in (0 : ℝ)..(2 * Real.pi), g θ φ
  have hF_cont : Continuous F :=
    Real.continuous_sin.mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hgc _ _)
  let rhs : ℝ → ℝ := fun θ =>
    (∫ φ in (0 : ℝ)..(2 * Real.pi),
      (realize q (sPt x ρ θ φ) * (ρ ^ 2 * realize (lap p) (sPt x ρ θ φ) -
          (2 * ρ * pR p x ρ θ φ + ρ ^ 2 * pRR p x ρ θ φ)) -
       realize p (sPt x ρ θ φ) * (ρ ^ 2 * realize (lap q) (sPt x ρ θ φ) -
          (2 * ρ * pR q x ρ θ φ + ρ ^ 2 * pRR q x ρ θ φ)))) * Real.sin θ
  have hrhs_cont : Continuous rhs := by
    refine Continuous.mul ?_ Real.continuous_sin
    have hs := cont_sPt_of x (continuous_const : Continuous fun _ : ℝ × ℝ => ρ) continuous_fst continuous_snd
    have hfc : Continuous (Function.uncurry fun θ φ =>
        realize q (sPt x ρ θ φ) * (ρ ^ 2 * realize (lap p) (sPt x ρ θ φ) -
            (2 * ρ * pR p x ρ θ φ + ρ ^ 2 * pRR p x ρ θ φ)) -
         realize p (sPt x ρ θ φ) * (ρ ^ 2 * realize (lap q) (sPt x ρ θ φ) -
            (2 * ρ * pR q x ρ θ φ + ρ ^ 2 * pRR q x ρ θ φ))) :=
      (((cont_realize q).comp hs).mul
        ((continuous_const.mul ((cont_realize (lap p)).comp hs)).sub
          ((continuous_const.mul (cont_pR_of p x continuous_const continuous_fst continuous_snd)).add
           (continuous_const.mul (cont_pRR_of p x continuous_const continuous_fst continuous_snd))))).sub
      (((cont_realize p).comp hs).mul
        ((continuous_const.mul ((cont_realize (lap q)).comp hs)).sub
          ((continuous_const.mul (cont_pR_of q x continuous_const continuous_fst continuous_snd)).add
           (continuous_const.mul (cont_pRR_of q x continuous_const continuous_fst continuous_snd)))))
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hfc _ _
  have hFd : ∀ θ ∈ Ioo (0 : ℝ) Real.pi, HasDerivAt F (rhs θ) θ := by
    intro θ hθ
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    have hgd := deriv_param_int hgc hg'c (fun t φ =>
      ((hasDerivAt_p_t q x ρ t φ).mul (hasDerivAt_pT_t p x ρ t φ)).sub
        ((hasDerivAt_p_t p x ρ t φ).mul (hasDerivAt_pT_t q x ρ t φ))
      |>.congr_deriv (by ring)) θ
    have hprod := (Real.hasDerivAt_sin θ).mul hgd
    refine hprod.congr_deriv ?_
    have hi_g : IntervalIntegrable (g θ) volume 0 (2 * Real.pi) :=
      (hgc.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    have hi_g' : IntervalIntegrable (g' θ) volume 0 (2 * Real.pi) :=
      (hg'c.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    have hi_p : IntervalIntegrable (fun φ =>
        realize q (sPt x ρ θ φ) * pPP p x ρ θ φ - realize p (sPt x ρ θ φ) * pPP q x ρ θ φ)
        volume 0 (2 * Real.pi) :=
      ((((cont_realize q).comp (cont_sPt_of x continuous_const continuous_const continuous_id)).mul
          (cont_pPP_of p x continuous_const continuous_const continuous_id)).sub
        (((cont_realize p).comp (cont_sPt_of x continuous_const continuous_const continuous_id)).mul
          (cont_pPP_of q x continuous_const continuous_const continuous_id))).intervalIntegrable _ _
    have hpt (φ : ℝ) :
        Real.cos θ * g θ φ + Real.sin θ * g' θ φ +
          (1 / Real.sin θ) * (realize q (sPt x ρ θ φ) * pPP p x ρ θ φ -
            realize p (sPt x ρ θ φ) * pPP q x ρ θ φ) =
        (realize q (sPt x ρ θ φ) * (ρ ^ 2 * realize (lap p) (sPt x ρ θ φ) -
            (2 * ρ * pR p x ρ θ φ + ρ ^ 2 * pRR p x ρ θ φ)) -
         realize p (sPt x ρ θ φ) * (ρ ^ 2 * realize (lap q) (sPt x ρ θ φ) -
            (2 * ρ * pR q x ρ θ φ + ρ ^ 2 * pRR q x ρ θ φ))) * Real.sin θ := by
      have hp := spherical_lap_poly p x ρ θ φ hsin_pos.ne'
      have hq := spherical_lap_poly q x ρ θ φ hsin_pos.ne'
      change Real.sin θ * (2 * ρ * pR p x ρ θ φ + ρ ^ 2 * pRR p x ρ θ φ) +
          (Real.cos θ * pT p x ρ θ φ + Real.sin θ * pTT p x ρ θ φ) +
          (1 / Real.sin θ) * pPP p x ρ θ φ =
        ρ ^ 2 * Real.sin θ * realize (lap p) (sPt x ρ θ φ) at hp
      change Real.sin θ * (2 * ρ * pR q x ρ θ φ + ρ ^ 2 * pRR q x ρ θ φ) +
          (Real.cos θ * pT q x ρ θ φ + Real.sin θ * pTT q x ρ θ φ) +
          (1 / Real.sin θ) * pPP q x ρ θ φ =
        ρ ^ 2 * Real.sin θ * realize (lap q) (sPt x ρ θ φ) at hq
      dsimp only [g, g']
      linear_combination realize q (sPt x ρ θ φ) * hp - realize p (sPt x ρ θ φ) * hq
    have hint_eq := intervalIntegral.integral_congr (μ := volume) (a := 0) (b := 2 * Real.pi)
      fun φ _ => hpt φ
    rw [intervalIntegral.integral_add ((hi_g.const_mul _).add (hi_g'.const_mul _))
        (hi_p.const_mul _),
      intervalIntegral.integral_add (hi_g.const_mul _) (hi_g'.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, phi_green_zero p q x ρ θ, mul_zero, add_zero,
      intervalIntegral.integral_mul_const] at hint_eq
    exact hint_eq
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le Real.pi_pos.le
    hF_cont.continuousOn (fun θ hθ => hFd θ hθ) (hrhs_cont.intervalIntegrable _ _)
  simpa [rhs, F, Real.sin_pi, Real.sin_zero] using hftc

private lemma hom_radial_eval {l : ℕ} {p : Poly} (hp : p.IsHomogeneous l) (θ φ ρ : ℝ) :
    realize p (sPt 0 ρ θ φ) = ρ ^ l * realize p (spherePt θ φ) := by
  have he : sPt 0 ρ θ φ = ρ • spherePt θ φ := by simp [sPt]
  rw [he]
  simpa [realize, smul_eq_mul] using hp.eval_smul ρ (spherePt θ φ)

private lemma hom_radial_lap_term {l : ℕ} {p : Poly} (hp : p.IsHomogeneous l) (θ φ : ℝ) :
    2 * 1 * pR p 0 1 θ φ + 1 ^ 2 * pRR p 0 1 θ φ =
      (l : ℝ) * ((l : ℝ) + 1) * realize p (spherePt θ φ) := by
  have hd1 (ρ : ℝ) : pR p 0 ρ θ φ = (l : ℝ) * ρ ^ (l - 1) * realize p (spherePt θ φ) := by
    have h1 := hasDerivAt_p_r p 0 ρ θ φ
    have h2 : HasDerivAt (fun r : ℝ => r ^ l * realize p (spherePt θ φ))
        ((l : ℝ) * ρ ^ (l - 1) * realize p (spherePt θ φ)) ρ :=
      (hasDerivAt_pow l ρ).mul_const _
    have heq : (fun r => realize p (sPt 0 r θ φ)) = fun r => r ^ l * realize p (spherePt θ φ) :=
      funext fun r => hom_radial_eval hp θ φ r
    rw [heq] at h1
    exact h1.unique h2
  have h1 := hasDerivAt_pR_r p 0 1 θ φ
  have h2 : HasDerivAt (fun r : ℝ => (l : ℝ) * r ^ (l - 1) * realize p (spherePt θ φ))
      ((l : ℝ) * ((l - 1 : ℕ) : ℝ) * (1 : ℝ) ^ (l - 1 - 1) * realize p (spherePt θ φ)) 1 :=
    (((hasDerivAt_pow (l - 1) 1).const_mul (l : ℝ)).mul_const _).congr_deriv (by ring)
  have heq : (fun r => pR p 0 r θ φ) = fun r => (l : ℝ) * r ^ (l - 1) * realize p (spherePt θ φ) :=
    funext hd1
  rw [heq] at h1
  have hRR : pRR p 0 1 θ φ = (l : ℝ) * ((l - 1 : ℕ) : ℝ) * realize p (spherePt θ φ) := by
    simpa using h1.unique h2
  rw [hd1 1, hRR]
  cases l with
  | zero => simp
  | succ l => push_cast; ring

/-- Orthogonality of homogeneous harmonic polynomials of distinct degrees on `S²`. -/
theorem harm_orthogonal {l m : ℕ} {p q : Poly}
    (hp : p.IsHomogeneous l) (hlp : lap p = 0)
    (hq : q.IsHomogeneous m) (hlq : lap q = 0) (hne : l ≠ m) :
    sphereInt (fun x => realize p x * realize q x) = 0 := by
  have hg := green_sphere_zero p q 0 1
  have hcoef : ((m : ℝ) * ((m : ℝ) + 1) - (l : ℝ) * ((l : ℝ) + 1)) *
      sphereInt (fun x => realize p x * realize q x) = 0 := by
    have heq : (fun θ =>
        (∫ φ in (0 : ℝ)..(2 * Real.pi),
          (realize q (sPt 0 1 θ φ) * (1 ^ 2 * realize (lap p) (sPt 0 1 θ φ) -
              (2 * 1 * pR p 0 1 θ φ + 1 ^ 2 * pRR p 0 1 θ φ)) -
           realize p (sPt 0 1 θ φ) * (1 ^ 2 * realize (lap q) (sPt 0 1 θ φ) -
              (2 * 1 * pR q 0 1 θ φ + 1 ^ 2 * pRR q 0 1 θ φ)))) * Real.sin θ) =
        fun θ => ((m : ℝ) * ((m : ℝ) + 1) - (l : ℝ) * ((l : ℝ) + 1)) *
          ((∫ φ in (0 : ℝ)..(2 * Real.pi),
            realize p (spherePt θ φ) * realize q (spherePt θ φ)) * Real.sin θ) := by
      funext θ
      have hφ : (fun φ =>
          realize q (sPt 0 1 θ φ) * (1 ^ 2 * realize (lap p) (sPt 0 1 θ φ) -
              (2 * 1 * pR p 0 1 θ φ + 1 ^ 2 * pRR p 0 1 θ φ)) -
           realize p (sPt 0 1 θ φ) * (1 ^ 2 * realize (lap q) (sPt 0 1 θ φ) -
              (2 * 1 * pR q 0 1 θ φ + 1 ^ 2 * pRR q 0 1 θ φ))) =
          fun φ => ((m : ℝ) * ((m : ℝ) + 1) - (l : ℝ) * ((l : ℝ) + 1)) *
            (realize p (spherePt θ φ) * realize q (spherePt θ φ)) := by
        funext φ
        rw [hlp, hlq, hom_radial_lap_term hp θ φ, hom_radial_lap_term hq θ φ]
        simp only [sPt, one_smul, zero_add, realize, map_zero]
        ring
      rw [hφ, intervalIntegral.integral_const_mul]; ring
    rw [heq, intervalIntegral.integral_const_mul] at hg
    exact hg
  have hne_eig : (m : ℝ) * ((m : ℝ) + 1) - (l : ℝ) * ((l : ℝ) + 1) ≠ 0 := by
    intro h0
    have hfac : ((m : ℝ) - (l : ℝ)) * ((m : ℝ) + (l : ℝ) + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact hne (by exact_mod_cast (sub_eq_zero.mp h1).symm)
    · have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hl : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
      linarith
  exact (mul_eq_zero.mp hcoef).resolve_left hne_eig

/-- Spherical mean-value property for any harmonic polynomial on `ℝ³`. -/
theorem harm_mean_value {h : Poly} (hlap : lap h = 0) (x : Point) (ρ : ℝ) :
    sphereInt (fun w => realize h (x + ρ • w)) = 4 * Real.pi * realize h x := by
  let M : ℝ → ℝ := fun r => sphereInt (fun w => realize h (x + r • w))
  let M' : ℝ → ℝ := fun r =>
    ∫ θ in (0 : ℝ)..Real.pi, (∫ φ in (0 : ℝ)..(2 * Real.pi), pR h x r θ φ) * Real.sin θ
  have hMd (r : ℝ) : HasDerivAt M (M' r) r := by
    have hinner (θ : ℝ) : HasDerivAt
        (fun u => (∫ φ in (0 : ℝ)..(2 * Real.pi), realize h (sPt x u θ φ)) * Real.sin θ)
        ((∫ φ in (0 : ℝ)..(2 * Real.pi), pR h x r θ φ) * Real.sin θ) r := by
      have hf : Continuous (Function.uncurry fun u φ => realize h (sPt x u θ φ)) :=
        (cont_realize h).comp (cont_sPt_of x continuous_fst continuous_const continuous_snd)
      have hf' : Continuous (Function.uncurry fun u φ => pR h x u θ φ) :=
        cont_pR_of h x continuous_fst continuous_const continuous_snd
      exact (deriv_param_int hf hf' (fun u φ => hasDerivAt_p_r h x u θ φ) r).mul_const _
    have hFc : Continuous (Function.uncurry fun u θ =>
        (∫ φ in (0 : ℝ)..(2 * Real.pi), realize h (sPt x u θ φ)) * Real.sin θ) :=
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun (z : ℝ × ℝ) φ => realize h (sPt x z.1 z.2 φ))
        ((cont_realize h).comp (cont_sPt_of x (continuous_fst.comp continuous_fst)
          (continuous_snd.comp continuous_fst) continuous_snd)) _ _).mul
        (Real.continuous_sin.comp continuous_snd)
    have hF'c : Continuous (Function.uncurry fun u θ =>
        (∫ φ in (0 : ℝ)..(2 * Real.pi), pR h x u θ φ) * Real.sin θ) :=
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun (z : ℝ × ℝ) φ => pR h x z.1 z.2 φ)
        (cont_pR_of h x (continuous_fst.comp continuous_fst)
          (continuous_snd.comp continuous_fst) continuous_snd) _ _).mul
        (Real.continuous_sin.comp continuous_snd)
    have hK : IsCompact (Metric.closedBall r 1 ×ˢ Icc (0 : ℝ) Real.pi) :=
      (isCompact_closedBall r 1).prod isCompact_Icc
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hF'c.continuousOn
    exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun u θ => (∫ φ in (0 : ℝ)..(2 * Real.pi), realize h (sPt x u θ φ)) * Real.sin θ)
      (F' := fun u θ => (∫ φ in (0 : ℝ)..(2 * Real.pi), pR h x u θ φ) * Real.sin θ)
      (Metric.closedBall_mem_nhds r one_pos)
      (Eventually.of_forall fun u =>
        (hFc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      ((hFc.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
      (hF'c.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun θ hθ u hu =>
        hB (u, θ) ⟨hu, Ioc_subset_Icc_self (uIoc_of_le Real.pi_pos.le ▸ hθ)⟩)
      intervalIntegrable_const
      (Eventually.of_forall fun θ _ u _ => by
        have hf : Continuous (Function.uncurry fun v φ => realize h (sPt x v θ φ)) :=
          (cont_realize h).comp (cont_sPt_of x continuous_fst continuous_const continuous_snd)
        have hf' : Continuous (Function.uncurry fun v φ => pR h x v θ φ) :=
          cont_pR_of h x continuous_fst continuous_const continuous_snd
        exact (deriv_param_int hf hf' (fun v φ => hasDerivAt_p_r h x v θ φ) u).mul_const (Real.sin θ))).2
  have hM'_zero (r : ℝ) : r ^ 2 * M' r = 0 := by
    let Q : ℝ → ℝ := fun u => u ^ 2 * M' u
    have hQd (u : ℝ) : HasDerivAt Q 0 u := by
      have hterm_c : Continuous (Function.uncurry fun v θ =>
          (∫ φ in (0 : ℝ)..(2 * Real.pi),
            (2 * v * pR h x v θ φ + v ^ 2 * pRR h x v θ φ)) * Real.sin θ) := by
        have hf : Continuous (Function.uncurry fun (z : ℝ × ℝ) φ =>
            2 * z.1 * pR h x z.1 z.2 φ + z.1 ^ 2 * pRR h x z.1 z.2 φ) := by
          have hv : Continuous (fun p : (ℝ × ℝ) × ℝ => p.1.1) := continuous_fst.comp continuous_fst
          have ht : Continuous (fun p : (ℝ × ℝ) × ℝ => p.1.2) := continuous_snd.comp continuous_fst
          have hp : Continuous (fun p : (ℝ × ℝ) × ℝ => p.2) := continuous_snd
          exact (((continuous_const.mul hv).mul (cont_pR_of h x hv ht hp)).add
            ((hv.pow 2).mul (cont_pRR_of h x hv ht hp)))
        exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          hf _ _).mul (Real.continuous_sin.comp continuous_snd)
      have hQc : Continuous (Function.uncurry fun v θ =>
          (∫ φ in (0 : ℝ)..(2 * Real.pi), v ^ 2 * pR h x v θ φ) * Real.sin θ) := by
        have hf : Continuous (Function.uncurry fun (z : ℝ × ℝ) φ => z.1 ^ 2 * pR h x z.1 z.2 φ) := by
          have hv : Continuous (fun p : (ℝ × ℝ) × ℝ => p.1.1) := continuous_fst.comp continuous_fst
          have ht : Continuous (fun p : (ℝ × ℝ) × ℝ => p.1.2) := continuous_snd.comp continuous_fst
          have hp : Continuous (fun p : (ℝ × ℝ) × ℝ => p.2) := continuous_snd
          exact (hv.pow 2).mul (cont_pR_of h x hv ht hp)
        exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          hf _ _).mul (Real.continuous_sin.comp continuous_snd)
      have hQ_eq : Q = fun v => ∫ θ in (0 : ℝ)..Real.pi,
          (∫ φ in (0 : ℝ)..(2 * Real.pi), v ^ 2 * pR h x v θ φ) * Real.sin θ := by
        funext v; simp only [Q, M', intervalIntegral.integral_const_mul, mul_assoc]
      rw [hQ_eq]
      have hK : IsCompact (Metric.closedBall u 1 ×ˢ Icc (0 : ℝ) Real.pi) :=
        (isCompact_closedBall u 1).prod isCompact_Icc
      obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hterm_c.continuousOn
      have hraw := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (μ := volume) (a := 0) (b := Real.pi)
        (F := fun v θ => (∫ φ in (0 : ℝ)..(2 * Real.pi), v ^ 2 * pR h x v θ φ) * Real.sin θ)
        (F' := fun v θ => (∫ φ in (0 : ℝ)..(2 * Real.pi),
            (2 * v * pR h x v θ φ + v ^ 2 * pRR h x v θ φ)) * Real.sin θ)
        (Metric.closedBall_mem_nhds u one_pos)
        (Eventually.of_forall fun v =>
          (hQc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        ((hQc.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
        (hterm_c.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        (Eventually.of_forall fun θ hθ v hv =>
          hB (v, θ) ⟨hv, Ioc_subset_Icc_self (uIoc_of_le Real.pi_pos.le ▸ hθ)⟩)
        intervalIntegrable_const
        (Eventually.of_forall fun θ _ v _ => by
          have hf : Continuous (Function.uncurry fun w φ => w ^ 2 * pR h x w θ φ) :=
            (continuous_fst.pow 2).mul
              (cont_pR_of h x continuous_fst continuous_const continuous_snd)
          have hf' : Continuous (Function.uncurry fun w φ =>
              2 * w * pR h x w θ φ + w ^ 2 * pRR h x w θ φ) :=
            ((continuous_const.mul continuous_fst).mul
              (cont_pR_of h x continuous_fst continuous_const continuous_snd)).add
              ((continuous_fst.pow 2).mul
                (cont_pRR_of h x continuous_fst continuous_const continuous_snd))
          exact (deriv_param_int hf hf' (fun w φ =>
            ((hasDerivAt_pow 2 w).mul (hasDerivAt_pR_r h x w θ φ)).congr_deriv (by ring)) v).mul_const (Real.sin θ))).2
      refine hraw.congr_deriv ?_
      have hg := green_sphere_zero h 1 x u
      have heq : (fun θ =>
          (∫ φ in (0 : ℝ)..(2 * Real.pi),
            (2 * u * pR h x u θ φ + u ^ 2 * pRR h x u θ φ)) * Real.sin θ) =
          fun θ => -((∫ φ in (0 : ℝ)..(2 * Real.pi),
            (realize (1 : Poly) (sPt x u θ φ) * (u ^ 2 * realize (lap h) (sPt x u θ φ) -
                (2 * u * pR h x u θ φ + u ^ 2 * pRR h x u θ φ)) -
             realize h (sPt x u θ φ) * (u ^ 2 * realize (lap (1 : Poly)) (sPt x u θ φ) -
                (2 * u * pR (1 : Poly) x u θ φ + u ^ 2 * pRR (1 : Poly) x u θ φ)))) * Real.sin θ) := by
        funext θ
        have h1lap : lap (1 : Poly) = 0 := by simp [lap]
        have h1R (φ : ℝ) : pR (1 : Poly) x u θ φ = 0 := by simp [pR, realize]
        have h1RR (φ : ℝ) : pRR (1 : Poly) x u θ φ = 0 := by simp [pRR, realize]
        simp_rw [hlap, h1lap, h1R, h1RR, realize, map_one, map_zero]
        have hsimp : (fun φ => 1 * (u ^ 2 * 0 - (2 * u * pR h x u θ φ + u ^ 2 * pRR h x u θ φ)) -
            eval (sPt x u θ φ) h * (u ^ 2 * 0 - (2 * u * 0 + u ^ 2 * 0))) =
            fun φ => -(2 * u * pR h x u θ φ + u ^ 2 * pRR h x u θ φ) := by funext φ; ring
        rw [hsimp, intervalIntegral.integral_neg]; ring
      rw [heq, intervalIntegral.integral_neg, hg, neg_zero]
    have hconst := is_const_of_deriv_eq_zero (fun u => (hQd u).differentiableAt)
      (fun u => (hQd u).deriv) r 0
    simpa [Q] using hconst
  have hM'_eq_zero (r : ℝ) : M' r = 0 := by
    by_cases hr : r = 0
    · subst hr
      have hc : Continuous M' :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun u θ => (∫ φ in (0 : ℝ)..(2 * Real.pi), pR h x u θ φ) * Real.sin θ)
          ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            (f := fun (z : ℝ × ℝ) φ => pR h x z.1 z.2 φ)
            (cont_pR_of h x (continuous_fst.comp continuous_fst)
              (continuous_snd.comp continuous_fst) continuous_snd)
            _ _).mul (Real.continuous_sin.comp continuous_snd)) _ _
      have hlim : Tendsto M' (𝓝[≠] (0 : ℝ)) (𝓝 (M' 0)) :=
        hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hev : ∀ᶠ r : ℝ in 𝓝[≠] (0 : ℝ), M' r = 0 :=
        eventually_nhdsWithin_of_forall fun r hr =>
          (mul_eq_zero.mp (hM'_zero r)).resolve_left (pow_ne_zero 2 hr)
      exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))
    · exact (mul_eq_zero.mp (hM'_zero r)).resolve_left (pow_ne_zero 2 hr)
  have hconst := is_const_of_deriv_eq_zero (fun r => (hMd r).differentiableAt)
    (fun r => (hMd r).deriv.trans (hM'_eq_zero r)) ρ 0
  simpa [M, sphereInt_const] using hconst

end Heat.Helmholtz.SolidHarmonic
