module

public import Heat.Flows.ClassicalHeat
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Filter Set
open scoped Topology

namespace RayReach

/-- Global unique continuation of classical heat solutions from a spatial
germ at any single point `ξ ∈ B` (`prop:reach(2)`, final sentence). -/
theorem ClassicalOn.unique_of_germ {B : Set Point} {I : Set ℝ} {u v : ℝ → Scalar}
    (ho : IsOpen B) (hc : IsPreconnected B) (hi : IsOpen I)
    (hu : ClassicalOn B I u) (hv : ClassicalOn B I v)
    {ξ : Point} (hξ : ξ ∈ B) (heq : ∀ t ∈ I, u t =ᶠ[𝓝 ξ] v t) :
    ∀ t ∈ I, ∀ x ∈ B, u t x = v t x := by
  intro t ht x hx
  have hau : AnalyticOnNhd ℝ (u t) B := hu.spatial_analytic ho hi t ht
  have hav : AnalyticOnNhd ℝ (v t) B := hv.spatial_analytic ho hi t ht
  exact hau.eqOn_of_preconnected_of_eventuallyEq hav hc hξ (heq t ht) hx

/-- Euclidean norm squared on `Point = Fin 3 → ℝ`. -/
def normSq (x : Point) : ℝ := x ⬝ᵥ x

/-- Euclidean norm on `Point`. -/
def euclNorm (x : Point) : ℝ := √(normSq x)

/-- Ray exit distance `d(θ) = -ξ·θ + √((ξ·θ)² + R² - |ξ|²)` from `ξ ∈ B_R(0)`
along a unit direction `θ ∈ S²` (`prop:reach(2)`). -/
def rayDist (R : ℝ) (ξ θ : Point) : ℝ :=
  -(ξ ⬝ᵥ θ) + √((ξ ⬝ᵥ θ) ^ 2 + (R ^ 2 - normSq ξ))

/-- Conformal-lens exponent `ε = (R - |ξ|) / (512 R)` (`prop:reach(2)`). -/
def lensEps (R : ℝ) (ξ : Point) : ℝ := (R - euclNorm ξ) / (512 * R)

/-- Conformal-lens map `g(w) = 1 - (1 - w)^ε` on `ℂ` (`prop:reach(2)`). -/
def lensMap (ε : ℝ) (w : ℂ) : ℂ := 1 - (1 - w) ^ (ε : ℂ)

/-- Real ray-coordinate map `w(r, θ) = 1 - (1 - r / d(θ))^{1/ε}` (`prop:reach(2)`). -/
def lensInv (ε r d : ℝ) : ℝ := 1 - (1 - r / d) ^ (ε⁻¹)

lemma normSq_nonneg (x : Point) : 0 ≤ normSq x := by
  simp only [normSq,dotProduct,Fin.sum_univ_three]
  nlinarith [sq_nonneg (x 0),sq_nonneg (x 1),sq_nonneg (x 2)]

lemma euclNorm_nonneg (x : Point) : 0 ≤ euclNorm x := sqrt_nonneg _

lemma euclNorm_sq (x : Point) : euclNorm x ^ 2 = normSq x :=
  sq_sqrt (normSq_nonneg x)

lemma rayDist_pos {R : ℝ} {ξ θ : Point} (hR : 0 < R) (hξ : euclNorm ξ < R) :
    0 < rayDist R ξ θ := by
  have hsq : normSq ξ < R ^ 2 := by
    rw [← euclNorm_sq ξ]; exact sq_lt_sq' (by linarith [euclNorm_nonneg ξ]) hξ
  have hrad : (ξ ⬝ᵥ θ) ^ 2 < (ξ ⬝ᵥ θ) ^ 2 + (R ^ 2 - normSq ξ) := by linarith
  have hsqrt : |ξ ⬝ᵥ θ| < √((ξ ⬝ᵥ θ) ^ 2 + (R ^ 2 - normSq ξ)) := by
    rw [← sqrt_sq_eq_abs]; exact sqrt_lt_sqrt (sq_nonneg _) hrad
  unfold rayDist; linarith [le_abs_self (ξ ⬝ᵥ θ)]

lemma rayDist_exit {R : ℝ} {ξ θ : Point} (hR : 0 < R) (hξ : euclNorm ξ < R)
    (hθ : normSq θ = 1) :
    euclNorm (ξ + rayDist R ξ θ • θ) = R := by
  have hd : normSq (ξ + rayDist R ξ θ • θ) = R ^ 2 := by
    have hsq : normSq ξ < R ^ 2 := by
      rw [← euclNorm_sq ξ]; exact sq_lt_sq' (by linarith [euclNorm_nonneg ξ]) hξ
    have hnn : 0 ≤ (ξ ⬝ᵥ θ) ^ 2 + (R ^ 2 - normSq ξ) := by linarith [sq_nonneg (ξ ⬝ᵥ θ)]
    have hsr : √((ξ ⬝ᵥ θ) ^ 2 + (R ^ 2 - normSq ξ)) ^ 2 = (ξ ⬝ᵥ θ) ^ 2 + (R ^ 2 - normSq ξ) :=
      sq_sqrt hnn
    have hθ' : θ ⬝ᵥ θ = 1 := hθ
    change (ξ + rayDist R ξ θ • θ) ⬝ᵥ (ξ + rayDist R ξ θ • θ) = R ^ 2
    rw [add_dotProduct,dotProduct_add,dotProduct_add,smul_dotProduct,dotProduct_smul,
      smul_dotProduct,dotProduct_smul,dotProduct_comm θ ξ,hθ']
    simp only [smul_eq_mul,rayDist]
    rw [show ξ ⬝ᵥ ξ = normSq ξ from rfl]
    linear_combination hsr
  rw [euclNorm,hd,sqrt_sq hR.le]

lemma rayDist_le_two_R {R : ℝ} {ξ θ : Point} (hR : 0 < R) (hξ : euclNorm ξ < R)
    (hθ : normSq θ = 1) :
    rayDist R ξ θ ≤ 2 * R := by
  have hcs : |ξ ⬝ᵥ θ| ≤ euclNorm ξ := by
    have hsq : (ξ ⬝ᵥ θ) ^ 2 ≤ normSq ξ * normSq θ := by
      simp only [normSq,dotProduct,Fin.sum_univ_three]
      nlinarith [sq_nonneg (ξ 0 * θ 1 - ξ 1 * θ 0),
        sq_nonneg (ξ 0 * θ 2 - ξ 2 * θ 0),sq_nonneg (ξ 1 * θ 2 - ξ 2 * θ 1)]
    rw [hθ,mul_one,← euclNorm_sq ξ] at hsq
    exact (sq_le_sq.mp hsq).trans_eq (abs_of_nonneg (euclNorm_nonneg _))
  have hrad : (ξ ⬝ᵥ θ) ^ 2 + (R ^ 2 - normSq ξ) ≤ R ^ 2 := by
    have hsq : (ξ ⬝ᵥ θ) ^ 2 ≤ normSq ξ := by
      rw [← euclNorm_sq ξ]
      exact sq_le_sq.mpr (by rwa [abs_of_nonneg (euclNorm_nonneg _)])
    linarith
  have hsr : √((ξ ⬝ᵥ θ) ^ 2 + (R ^ 2 - normSq ξ)) ≤ R :=
    (sqrt_le_sqrt hrad).trans_eq (sqrt_sq hR.le)
  unfold rayDist; linarith [neg_le_abs (ξ ⬝ᵥ θ)]

lemma ray_inside {R : ℝ} {ξ θ : Point} (hR : 0 < R) (hξ : euclNorm ξ < R)
    (hθ : normSq θ = 1) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < rayDist R ξ θ) :
    euclNorm (ξ + r • θ) < R := by
  have hpos : 0 < rayDist R ξ θ := rayDist_pos hR hξ
  let t : ℝ := r / rayDist R ξ θ
  have ht0 : 0 ≤ t := div_nonneg hr0 hpos.le
  have ht1 : t < 1 := (div_lt_one hpos).mpr hr
  have hcomb : ξ + r • θ = (1 - t) • ξ + t • (ξ + rayDist R ξ θ • θ) := by
    funext i; simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,t]
    have hdne := hpos.ne'; field_simp; ring
  have htri (u v : Point) : euclNorm (u + v) ≤ euclNorm u + euclNorm v := by
    rw [← sq_le_sq₀ (euclNorm_nonneg _) (add_nonneg (euclNorm_nonneg _) (euclNorm_nonneg _)),
      add_sq,euclNorm_sq,euclNorm_sq,euclNorm_sq]
    have hcs : u ⬝ᵥ v ≤ euclNorm u * euclNorm v := by
      have hsq : (u ⬝ᵥ v) ^ 2 ≤ normSq u * normSq v := by
        simp only [normSq,dotProduct,Fin.sum_univ_three]
        nlinarith [sq_nonneg (u 0 * v 1 - u 1 * v 0),
          sq_nonneg (u 0 * v 2 - u 2 * v 0),sq_nonneg (u 1 * v 2 - u 2 * v 1)]
      have hm : (u ⬝ᵥ v) ^ 2 ≤ (euclNorm u * euclNorm v) ^ 2 := by
        rw [mul_pow,euclNorm_sq,euclNorm_sq]; exact hsq
      exact le_of_abs_le ((sq_le_sq.mp hm).trans_eq
        (abs_of_nonneg (mul_nonneg (euclNorm_nonneg _) (euclNorm_nonneg _))))
    have hd : normSq (u + v) = normSq u + 2 * (u ⬝ᵥ v) + normSq v := by
      simp only [normSq,add_dotProduct,dotProduct_add,dotProduct_comm v u]; ring
    linarith
  have hsm (c : ℝ) (hc : 0 ≤ c) (u : Point) : euclNorm (c • u) = c * euclNorm u := by
    unfold euclNorm normSq
    rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,
      show c * c = c ^ 2 by ring,sqrt_mul (sq_nonneg c),sqrt_sq hc]
  rw [hcomb]
  calc euclNorm ((1 - t) • ξ + t • (ξ + rayDist R ξ θ • θ))
      ≤ euclNorm ((1 - t) • ξ) + euclNorm (t • (ξ + rayDist R ξ θ • θ)) := htri _ _
    _ = (1 - t) * euclNorm ξ + t * R := by
        rw [hsm _ (by linarith),hsm _ ht0,rayDist_exit hR hξ hθ]
    _ < (1 - t) * R + t * R := by gcongr
    _ = R := by ring

/-- Exact real inversion between the conformal-lens coordinate `w` and
the ray fraction `r / d(θ) ∈ [0, 1)`. -/
theorem lens_real_inverse {ε r d : ℝ} (hε : 0 < ε) (hd : 0 < d) (hr : r < d) :
    (lensMap ε (lensInv ε r d : ℂ)).re = r / d := by
  have hs : 0 < 1 - r / d := sub_pos.mpr ((div_lt_one hd).mpr hr)
  have h1 : (1 : ℂ) - (lensInv ε r d : ℂ) = (((1 - r / d) ^ ε⁻¹ : ℝ) : ℂ) := by
    unfold lensInv; push_cast; ring
  unfold lensMap
  rw [h1,← Complex.ofReal_cpow (rpow_nonneg hs.le _),← rpow_mul hs.le,
    inv_mul_cancel₀ hε.ne',rpow_one]
  change (1 - ((1 - r / d : ℝ) : ℂ)).re = r / d
  rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.ofReal_re]
  ring

/-- Exact unit-disk conformal-lens margin (`prop:reach(2)` proof): for
every `ξ ∈ B_R(0)`, `θ ∈ S²`, and `w ∈ 𝔻`, putting `ε = (R - |ξ|)/(512 R)`
and `t = Re(g(w))`, whenever `t ≥ 0` the imaginary excursion
`d(θ) * |Im(g(w))|` is strictly less than `D(ξ + t d(θ) θ) / 64`. -/
theorem lens_margin_nonneg {R : ℝ} {ξ θ : Point} (hR : 0 < R) (hξ : euclNorm ξ < R)
    (hθ : normSq θ = 1) {w : ℂ} (hw : ‖w‖ < 1)
    (ht0 : 0 ≤ (lensMap (lensEps R ξ) w).re) :
    rayDist R ξ θ * |(lensMap (lensEps R ξ) w).im| <
      (R - euclNorm (ξ + ((lensMap (lensEps R ξ) w).re * rayDist R ξ θ) • θ)) / 64 := by
  set ε : ℝ := lensEps R ξ
  set δ : ℝ := R - euclNorm ξ
  set d : ℝ := rayDist R ξ θ
  have hδ : 0 < δ := sub_pos.mpr hξ
  have hε_pos : 0 < ε := div_pos hδ (by positivity)
  have hε_le : ε ≤ 1 / 512 := by
    have : δ ≤ R := by linarith [euclNorm_nonneg ξ]
    unfold ε lensEps; rw [div_le_iff₀ (by positivity : (0 : ℝ) < 512 * R)]; linarith
  have hre_pos : 0 < (1 - w).re := by
    have : w.re ≤ ‖w‖ := Complex.re_le_norm w
    change 0 < 1 - w.re; linarith
  have harg_abs : |(1 - w).arg| ≤ π / 2 :=
    (Complex.abs_arg_le_pi_div_two_iff.mpr hre_pos.le)
  have h1w_pos : 0 < ‖1 - w‖ := norm_pos_iff.mpr (by
    intro hz
    have : (1 - w).re = 0 := by rw [hz]; rfl
    linarith)
  have hpow : (1 - w) ^ (ε : ℂ) =
      ((‖1 - w‖ ^ ε : ℝ) : ℂ) *
        (((cos (ε * (1 - w).arg) : ℝ) : ℂ) + ((sin (ε * (1 - w).arg) : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero (norm_pos_iff.mp h1w_pos)]
    have hlog : Complex.log (1 - w) * (ε : ℂ) =
        ((ε * log ‖1 - w‖ : ℝ) : ℂ) + ((ε * (1 - w).arg : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext
      · simp [Complex.log_re,mul_comm]
      · simp [Complex.log_im,mul_comm]
    rw [hlog,Complex.exp_add,← Complex.ofReal_exp,rpow_def_of_pos h1w_pos,
      mul_comm (log ‖1 - w‖) ε,Complex.exp_ofReal_mul_I]
  have hpow_re : ((1 - w) ^ (ε : ℂ)).re = ‖1 - w‖ ^ ε * cos (ε * (1 - w).arg) := by
    rw [hpow]
    simp only [Complex.mul_re,Complex.add_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,Complex.mul_im,Complex.add_im]
    ring
  have hpow_im : ((1 - w) ^ (ε : ℂ)).im = ‖1 - w‖ ^ ε * sin (ε * (1 - w).arg) := by
    rw [hpow]
    simp only [Complex.mul_re,Complex.add_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,Complex.mul_im,Complex.add_im]
    ring
  have hα_abs : |ε * (1 - w).arg| ≤ π / 1024 := by
    rw [abs_mul,abs_of_pos hε_pos]
    calc ε * |(1 - w).arg| ≤ (1 / 512) * (π / 2) := by gcongr
      _ = π / 1024 := by ring
  have hcos_ge : (1 / 2 : ℝ) ≤ cos (ε * (1 - w).arg) := by
    have hpi : π ≤ 4 := pi_le_four
    have hx : |ε * (1 - w).arg| ≤ π / 3 := by linarith [pi_pos]
    have h1 := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
      (by linarith [pi_pos]) hx
    rw [cos_abs,cos_pi_div_three] at h1
    exact h1
  have hsin_le : |sin (ε * (1 - w).arg)| ≤ ε * (π / 2) := by
    calc |sin (ε * (1 - w).arg)| ≤ |ε * (1 - w).arg| := abs_sin_le_abs
      _ = ε * |(1 - w).arg| := by rw [abs_mul,abs_of_pos hε_pos]
      _ ≤ ε * (π / 2) := by gcongr
  set t : ℝ := (lensMap ε w).re
  have ht_eq : 1 - t = ‖1 - w‖ ^ ε * cos (ε * (1 - w).arg) := by
    change 1 - (1 - ((1 - w) ^ (ε : ℂ)).re) = _
    rw [hpow_re]; ring
  have him_eq : |(lensMap ε w).im| = ‖1 - w‖ ^ ε * |sin (ε * (1 - w).arg)| := by
    change |(0 - ((1 - w) ^ (ε : ℂ)).im)| = _
    rw [zero_sub,abs_neg,hpow_im,abs_mul,abs_of_pos (rpow_pos_of_pos h1w_pos ε)]
  have h1mt_pos : 0 < 1 - t := by rw [ht_eq]; positivity
  have ht_le1 : t ≤ 1 := by linarith
  have hD_ge : (1 - t) * δ ≤ R - euclNorm (ξ + (t * d) • θ) := by
    have hcomb : ξ + (t * d) • θ = (1 - t) • ξ + t • (ξ + d • θ) := by
      funext i; simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring
    have htri (u v : Point) : euclNorm (u + v) ≤ euclNorm u + euclNorm v := by
      rw [← sq_le_sq₀ (euclNorm_nonneg _) (add_nonneg (euclNorm_nonneg _) (euclNorm_nonneg _)),
        add_sq,euclNorm_sq,euclNorm_sq,euclNorm_sq]
      have hcs : u ⬝ᵥ v ≤ euclNorm u * euclNorm v := by
        have hsq : (u ⬝ᵥ v) ^ 2 ≤ normSq u * normSq v := by
          simp only [normSq,dotProduct,Fin.sum_univ_three]
          nlinarith [sq_nonneg (u 0 * v 1 - u 1 * v 0),
            sq_nonneg (u 0 * v 2 - u 2 * v 0),sq_nonneg (u 1 * v 2 - u 2 * v 1)]
        have hm : (u ⬝ᵥ v) ^ 2 ≤ (euclNorm u * euclNorm v) ^ 2 := by
          rw [mul_pow,euclNorm_sq,euclNorm_sq]; exact hsq
        exact le_of_abs_le ((sq_le_sq.mp hm).trans_eq
          (abs_of_nonneg (mul_nonneg (euclNorm_nonneg _) (euclNorm_nonneg _))))
      have hd' : normSq (u + v) = normSq u + 2 * (u ⬝ᵥ v) + normSq v := by
        simp only [normSq,add_dotProduct,dotProduct_add,dotProduct_comm v u]; ring
      linarith
    have hsm (c : ℝ) (hc : 0 ≤ c) (u : Point) : euclNorm (c • u) = c * euclNorm u := by
      unfold euclNorm normSq
      rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,
        show c * c = c ^ 2 by ring,sqrt_mul (sq_nonneg c),sqrt_sq hc]
    have hbd : euclNorm (ξ + (t * d) • θ) ≤ (1 - t) * euclNorm ξ + t * R := by
      rw [hcomb]
      calc euclNorm ((1 - t) • ξ + t • (ξ + d • θ))
          ≤ euclNorm ((1 - t) • ξ) + euclNorm (t • (ξ + d • θ)) := htri _ _
        _ = (1 - t) * euclNorm ξ + t * R := by
            rw [hsm _ h1mt_pos.le,hsm _ ht0,rayDist_exit hR hξ hθ]
    unfold δ; linarith
  have hlhs : d * |(lensMap ε w).im| ≤ (π / 512) * ‖1 - w‖ ^ ε * δ := by
    rw [him_eq]
    have hd_le := rayDist_le_two_R hR hξ hθ
    calc d * (‖1 - w‖ ^ ε * |sin (ε * (1 - w).arg)|)
        ≤ (2 * R) * (‖1 - w‖ ^ ε * (ε * (π / 2))) := by gcongr
      _ = (π / 512) * ‖1 - w‖ ^ ε * δ := by
          unfold ε lensEps; have hRne := hR.ne'; field_simp; ring
  have hrhs : (1 / 128) * ‖1 - w‖ ^ ε * δ ≤ (R - euclNorm (ξ + (t * d) • θ)) / 64 := by
    calc (1 / 128) * ‖1 - w‖ ^ ε * δ
        = ((1 / 2) * ‖1 - w‖ ^ ε * δ) / 64 := by ring
      _ ≤ ((cos (ε * (1 - w).arg)) * ‖1 - w‖ ^ ε * δ) / 64 := by gcongr
      _ = (1 - t) * δ / 64 := by rw [ht_eq]; ring
      _ ≤ (R - euclNorm (ξ + (t * d) • θ)) / 64 := by gcongr
  have hconst : π / 512 < 1 / 128 := by linarith [pi_lt_four]
  have hpos_fac : 0 < ‖1 - w‖ ^ ε * δ := mul_pos (rpow_pos_of_pos h1w_pos ε) hδ
  calc d * |(lensMap ε w).im|
      ≤ (π / 512) * (‖1 - w‖ ^ ε * δ) := by linarith
    _ < (1 / 128) * (‖1 - w‖ ^ ε * δ) := mul_lt_mul_of_pos_right hconst hpos_fac
    _ ≤ (R - euclNorm (ξ + (t * d) • θ)) / 64 := by linarith

end RayReach
end Heat.Flows