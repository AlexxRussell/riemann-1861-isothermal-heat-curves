module

public import Heat.Global.RayReachLens
public import Heat.Flows.HeatAnalytic
public import Heat.Flows.HeatSpacetime
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

/-! Complexification of the Gaussian kernel representation from `Heat.Flows.HeatAnalytic`
and `Heat.Flows.HeatCutoff` (`prop:reach(1)`): every classical heat solution
`u ∈ C^{2,1}(B_R(0) × I)` extends uniquely to a holomorphic function `uC t` on
`⋃ X ∈ B_R(0), B^ℂ_{D(X)/32}(X)` (where `D(X) = R - |X|`), with explicit uniform
bounds on compact subsets of `B_R(0) × I` and `C¹` time dependence matching `(∂_t u)_ℂ`. -/

noncomputable section
namespace Heat.Global.RayReach
open Real Filter Set MeasureTheory Heat.Flows Heat.Flows.RayReach Heat.Flows.Thermal
open scoped Topology NNReal ENNReal

/-- Open Euclidean ball `B_R(0) ⊆ ℝ³`. -/
def openBallR (R : ℝ) : Set Point := {x : Point | euclNorm x < R}

/-- Complex Euclidean ball `B^ℂ_ρ(X) ⊆ ℂ³` centered at a real point `X`. -/
def cBall (X : Point) (ρ : ℝ) : Set (Fin 3 → ℂ) := {z | cDistSq z X < ρ ^ 2}

/-- Complexified squared distance `∑_i (y_i - z_i)²`. -/
def cSquareDist (z : Fin 3 → ℂ) (y : Point) : ℂ :=
  ∑ i : Fin 3, ((y i : ℂ) - z i) ^ 2

/-- Real part of a point in `ℂ³`. -/
def rePt (z : Fin 3 → ℂ) : Point := fun i => (z i).re

/-- Imaginary part of a point in `ℂ³`. -/
def imPt (z : Fin 3 → ℂ) : Point := fun i => (z i).im

/-- Complexified Gaussian heat-kernel weight `(s²)⁻¹ exp(-ζ / s²)` (extended by `0` at `s = 0`). -/
def weightC (s : ℝ) (ζ : ℂ) : ℂ :=
  if s = 0 then 0 else ((rate s : ℝ) : ℂ) * Complex.exp (-(ζ * ((rate s : ℝ) : ℂ)))

lemma cSquareDist_toC (x y : Point) : cSquareDist (toC x) y = (squareDist x y : ℂ) := by
  simp [cSquareDist, toC, squareDist]

lemma weightC_ofReal (s r : ℝ) : weightC s (r : ℂ) = (weight s r : ℂ) := by
  by_cases hs : s = 0
  · simp [weightC, weight, rate, hs]
  · simp [weightC, weight, hs, Complex.ofReal_exp]

lemma cSquareDist_re (z : Fin 3 → ℂ) (y : Point) :
    (cSquareDist z y).re = squareDist (rePt z) y - normSq (imPt z) := by
  simp only [cSquareDist, rePt, imPt, squareDist, normSq, dotProduct, Fin.sum_univ_three,
    Complex.add_re, sq, Complex.mul_re, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

lemma cDistSq_eq_normSq (z : Fin 3 → ℂ) (X : Point) :
    cDistSq z X = normSq (rePt z - X) + normSq (imPt z) := by
  simp only [cDistSq, rePt, imPt, normSq, dotProduct, Pi.sub_apply, Fin.sum_univ_three,
    Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

lemma isOpen_openBallR (R : ℝ) : IsOpen (openBallR R) := by
  unfold openBallR euclNorm normSq
  exact isOpen_lt (by fun_prop) continuous_const

lemma isOpen_cBall (X : Point) (ρ : ℝ) : IsOpen (cBall X ρ) := by
  unfold cBall cDistSq
  exact isOpen_lt (by fun_prop) continuous_const

lemma cBall_convex (X : Point) (ρ : ℝ) : Convex ℝ (cBall X ρ) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  change cDistSq (a • z₁ + b • z₂) X < ρ ^ 2
  have hconv_coord (i : Fin 3) :
      ‖a • z₁ i + b • z₂ i - (X i : ℂ)‖ ^ 2 ≤
        a * ‖z₁ i - (X i : ℂ)‖ ^ 2 + b * ‖z₂ i - (X i : ℂ)‖ ^ 2 := by
    have heq : a • z₁ i + b • z₂ i - (X i : ℂ) =
        a • (z₁ i - (X i : ℂ)) + b • (z₂ i - (X i : ℂ)) := by
      simp only [Complex.real_smul]
      have : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
      linear_combination (X i : ℂ) * this
    rw [heq]
    have htri : ‖a • (z₁ i - (X i : ℂ)) + b • (z₂ i - (X i : ℂ))‖ ≤
        a * ‖z₁ i - (X i : ℂ)‖ + b * ‖z₂ i - (X i : ℂ)‖ := by
      calc ‖a • (z₁ i - (X i : ℂ)) + b • (z₂ i - (X i : ℂ))‖
          ≤ ‖a • (z₁ i - (X i : ℂ))‖ + ‖b • (z₂ i - (X i : ℂ))‖ := norm_add_le _ _
        _ = a * ‖z₁ i - (X i : ℂ)‖ + b * ‖z₂ i - (X i : ℂ)‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have hsq : ‖a • (z₁ i - (X i : ℂ)) + b • (z₂ i - (X i : ℂ))‖ ^ 2 ≤
        (a * ‖z₁ i - (X i : ℂ)‖ + b * ‖z₂ i - (X i : ℂ)‖) ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (a • (z₁ i - (X i : ℂ)) + b • (z₂ i - (X i : ℂ)))]) htri
    have hjensen : (a * ‖z₁ i - (X i : ℂ)‖ + b * ‖z₂ i - (X i : ℂ)‖) ^ 2 ≤
        a * ‖z₁ i - (X i : ℂ)‖ ^ 2 + b * ‖z₂ i - (X i : ℂ)‖ ^ 2 := by
      have hdiff : a * ‖z₁ i - (X i : ℂ)‖ ^ 2 + b * ‖z₂ i - (X i : ℂ)‖ ^ 2 -
          (a * ‖z₁ i - (X i : ℂ)‖ + b * ‖z₂ i - (X i : ℂ)‖) ^ 2 =
          a * b * (‖z₁ i - (X i : ℂ)‖ - ‖z₂ i - (X i : ℂ)‖) ^ 2 := by
        have : a = 1 - b := by linarith
        subst this; ring
      have hnn : 0 ≤ a * b * (‖z₁ i - (X i : ℂ)‖ - ‖z₂ i - (X i : ℂ)‖) ^ 2 := by
        positivity
      linarith
    exact hsq.trans hjensen
  calc cDistSq (a • z₁ + b • z₂) X
      = ∑ i : Fin 3, ‖a • z₁ i + b • z₂ i - (X i : ℂ)‖ ^ 2 := rfl
    _ ≤ ∑ i : Fin 3, (a * ‖z₁ i - (X i : ℂ)‖ ^ 2 + b * ‖z₂ i - (X i : ℂ)‖ ^ 2) :=
        Finset.sum_le_sum fun i _ => hconv_coord i
    _ = a * cDistSq z₁ X + b * cDistSq z₂ X := by
        simp [cDistSq, Finset.sum_add_distrib, Finset.mul_sum]
    _ < a * ρ ^ 2 + b * ρ ^ 2 := by
        have h1 : cDistSq z₁ X < ρ ^ 2 := hz₁
        have h2 : cDistSq z₂ X < ρ ^ 2 := hz₂
        rcases eq_or_lt_of_le ha with rfl | ha'
        · simp at hab; subst hab; linarith
        · nlinarith
    _ = ρ ^ 2 := by linear_combination ρ ^ 2 * hab

lemma cBall_sub_re_mem {X : Point} {ρ : ℝ} {z : Fin 3 → ℂ} (hz : z ∈ cBall X ρ) :
    toC (rePt z) ∈ cBall X ρ := by
  change cDistSq (toC (rePt z)) X < ρ ^ 2
  rw [cDistSq_eq_normSq]
  have hz' : normSq (rePt z - X) + normSq (imPt z) < ρ ^ 2 := by
    rw [← cDistSq_eq_normSq]; exact hz
  have hre : rePt (toC (rePt z)) = rePt z := rfl
  have him : imPt (toC (rePt z)) = 0 := rfl
  rw [hre, him]
  have h0 : normSq 0 = 0 := by simp [normSq, dotProduct]
  rw [h0, add_zero]
  linarith [normSq_nonneg (imPt z)]

private lemma euclNorm_tri' (u v : Point) :
    euclNorm (u + v) ≤ euclNorm u + euclNorm v := by
  rw [← sq_le_sq₀ (euclNorm_nonneg _) (add_nonneg (euclNorm_nonneg _) (euclNorm_nonneg _)),
    add_sq, euclNorm_sq, euclNorm_sq, euclNorm_sq]
  have hcs : u ⬝ᵥ v ≤ euclNorm u * euclNorm v := by
    have hsq : (u ⬝ᵥ v) ^ 2 ≤ normSq u * normSq v := by
      simp only [normSq, dotProduct, Fin.sum_univ_three]
      nlinarith [sq_nonneg (u 0 * v 1 - u 1 * v 0),
        sq_nonneg (u 0 * v 2 - u 2 * v 0), sq_nonneg (u 1 * v 2 - u 2 * v 1)]
    have hm : (u ⬝ᵥ v) ^ 2 ≤ (euclNorm u * euclNorm v) ^ 2 := by
      rw [mul_pow, euclNorm_sq, euclNorm_sq]; exact hsq
    exact le_of_abs_le ((sq_le_sq.mp hm).trans_eq
      (abs_of_nonneg (mul_nonneg (euclNorm_nonneg _) (euclNorm_nonneg _))))
  have hd : normSq (u + v) = normSq u + 2 * (u ⬝ᵥ v) + normSq v := by
    simp only [normSq, add_dotProduct, dotProduct_add, dotProduct_comm v u]; ring
  linarith

private lemma euclNorm_le_sqrt3_norm (x : Point) : euclNorm x ≤ √3 * ‖x‖ := by
  rw [← sq_le_sq₀ (euclNorm_nonneg _) (by positivity), mul_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
    euclNorm_sq]
  have h (i : Fin 3) : x i ^ 2 ≤ ‖x‖ ^ 2 := by
    have hi : |x i| ≤ ‖x‖ := norm_le_pi_norm x i
    rw [← sq_abs (x i)]
    exact sq_le_sq' (by linarith [abs_nonneg (x i), norm_nonneg x]) hi
  simp only [normSq, dotProduct, Fin.sum_univ_three]
  linarith [h 0, h 1, h 2]

private lemma norm_le_euclNorm (x : Point) : ‖x‖ ≤ euclNorm x := by
  rw [pi_norm_le_iff_of_nonneg (euclNorm_nonneg x)]
  intro i
  rw [Real.norm_eq_abs, ← sq_le_sq₀ (abs_nonneg _) (euclNorm_nonneg _), sq_abs, euclNorm_sq]
  simp only [normSq, dotProduct, Fin.sum_univ_three]
  fin_cases i
  · dsimp; nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
  · dsimp; nlinarith [sq_nonneg (x 0), sq_nonneg (x 2)]
  · dsimp; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

/-- Elementary exponential decay bounds for `weightC`. -/
private lemma mul_exp_neg_le_one {u : ℝ} : u * exp (-u) ≤ 1 := by
  have h1 : u ≤ exp u := by linarith [add_one_le_exp u]
  calc u * exp (-u) ≤ exp u * exp (-u) := by gcongr
    _ = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]

private lemma sq_mul_exp_neg_le_four {u : ℝ} (hu : 0 ≤ u) : u ^ 2 * exp (-u) ≤ 4 := by
  have h1 : u / 2 ≤ exp (u / 2) := by linarith [add_one_le_exp (u / 2)]
  have h2 : (u / 2) ^ 2 ≤ exp (u / 2) ^ 2 := sq_le_sq' (by linarith [exp_pos (u / 2)]) h1
  rw [← exp_natCast_mul, show ((2 : ℕ) : ℝ) * (u / 2) = u by norm_num; ring] at h2
  have h3 : u ^ 2 ≤ 4 * exp u := by linarith
  calc u ^ 2 * exp (-u) ≤ (4 * exp u) * exp (-u) := by gcongr
    _ = 4 := by rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]

lemma norm_weightC_le {s : ℝ} {ζ : ℂ} {c : ℝ} (hc : 0 < c) (hre : c ≤ ζ.re) :
    ‖weightC s ζ‖ ≤ c⁻¹ := by
  by_cases hs : s = 0
  · simp [weightC, hs]; positivity
  · simp only [weightC, hs, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_of_nonneg (rate_nn s),
      Complex.norm_exp, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
    have h1 : exp (-(ζ.re * rate s)) ≤ exp (-(c * rate s)) :=
      exp_le_exp.mpr (by nlinarith [rate_nn s])
    have h2 : (c * rate s) * exp (-(c * rate s)) ≤ 1 :=
      mul_exp_neg_le_one
    calc rate s * exp (-(ζ.re * rate s))
        ≤ rate s * exp (-(c * rate s)) := mul_le_mul_of_nonneg_left h1 (rate_nn s)
      _ = c⁻¹ * ((c * rate s) * exp (-(c * rate s))) := by field_simp [hc.ne']
      _ ≤ c⁻¹ * 1 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hc.le)
      _ = c⁻¹ := mul_one _

lemma norm_rate_mul_weightC_le {s : ℝ} {ζ : ℂ} {c : ℝ} (hc : 0 < c) (hre : c ≤ ζ.re) :
    rate s * ‖weightC s ζ‖ ≤ 4 / c ^ 2 := by
  by_cases hs : s = 0
  · simp [weightC, hs]; positivity
  · simp only [weightC, hs, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_of_nonneg (rate_nn s),
      Complex.norm_exp, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
    have h1 : exp (-(ζ.re * rate s)) ≤ exp (-(c * rate s)) :=
      exp_le_exp.mpr (by nlinarith [rate_nn s])
    have h2 : (c * rate s) ^ 2 * exp (-(c * rate s)) ≤ 4 :=
      sq_mul_exp_neg_le_four (mul_nonneg hc.le (rate_nn s))
    calc rate s * (rate s * exp (-(ζ.re * rate s)))
        ≤ rate s * (rate s * exp (-(c * rate s))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (rate_nn s)) (rate_nn s)
      _ = (c ^ 2)⁻¹ * ((c * rate s) ^ 2 * exp (-(c * rate s))) := by field_simp [hc.ne']
      _ ≤ (c ^ 2)⁻¹ * 4 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 4 / c ^ 2 := by ring

lemma weightC_continuous_of_re_pos {c : ℝ} (hc : 0 < c) :
    ContinuousOn (fun p : ℝ × ℂ => weightC p.1 p.2) (Set.univ ×ˢ {ζ : ℂ | c ≤ ζ.re}) := by
  intro ⟨s, ζ⟩ hmem
  have hζ : c ≤ ζ.re := hmem.2
  by_cases hs : s = 0
  · subst hs
    rw [ContinuousWithinAt, show weightC 0 ζ = 0 by simp [weightC]]
    have hbd (p : ℝ × ℂ) (hp : p ∈ Set.univ ×ˢ {ζ : ℂ | c ≤ ζ.re}) :
        ‖weightC p.1 p.2‖ ≤ (4 / c ^ 2) * p.1 ^ 2 := by
      by_cases hp0 : p.1 = 0
      · simp [weightC, hp0]
      · have h2 := norm_rate_mul_weightC_le (s := p.1) (ζ := p.2) hc hp.2
        have hr : rate p.1 = (p.1 ^ 2)⁻¹ := rfl
        have hpos : 0 < p.1 ^ 2 := sq_pos_of_ne_zero hp0
        rw [hr] at h2
        calc ‖weightC p.1 p.2‖ = (p.1 ^ 2)⁻¹ * ‖weightC p.1 p.2‖ * p.1 ^ 2 := by
                field_simp [hpos.ne']
          _ ≤ (4 / c ^ 2) * p.1 ^ 2 := by gcongr
    apply squeeze_zero_norm' (Eventually.mono self_mem_nhdsWithin hbd)
    have : Tendsto (fun p : ℝ × ℂ => (4 / c ^ 2) * p.1 ^ 2) (𝓝 (0, ζ)) (𝓝 0) := by
      have hc0 : Continuous (fun p : ℝ × ℂ => (4 / c ^ 2) * p.1 ^ 2) := by fun_prop
      simpa using hc0.tendsto ((0 : ℝ), ζ)
    exact this.mono_left nhdsWithin_le_nhds
  · have hopen : IsOpen {p : ℝ × ℂ | p.1 ≠ 0} := isOpen_ne.preimage continuous_fst
    have hcont : ContinuousAt (fun p : ℝ × ℂ =>
        ((rate p.1 : ℝ) : ℂ) * Complex.exp (-(p.2 * ((rate p.1 : ℝ) : ℂ)))) (s, ζ) := by
      unfold rate
      fun_prop (disch := positivity)
    have hev : (fun p : ℝ × ℂ => weightC p.1 p.2) =ᶠ[𝓝 (s, ζ)]
        (fun p : ℝ × ℂ => ((rate p.1 : ℝ) : ℂ) * Complex.exp (-(p.2 * ((rate p.1 : ℝ) : ℂ)))) := by
      filter_upwards [hopen.mem_nhds hs] with p hp
      simp [weightC, hp]
    exact (hcont.congr hev.symm).continuousWithinAt

/-- Complex Fréchet derivative of `z ↦ weightC s (cSquareDist z y)`. -/
def dWeightC (s : ℝ) (y : Point) (z : Fin 3 → ℂ) : (Fin 3 → ℂ) →L[ℂ] ℂ :=
  (weightC s (cSquareDist z y) * ((2 * rate s : ℝ) : ℂ)) •
    ∑ i : Fin 3, ((y i : ℂ) - z i) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i

lemma hasFDerivAt_weightC (s : ℝ) (y : Point) (z : Fin 3 → ℂ) :
    HasFDerivAt (fun w : Fin 3 → ℂ => weightC s (cSquareDist w y)) (dWeightC s y z) z := by
  by_cases hs : s = 0
  · subst hs
    have : (fun w : Fin 3 → ℂ => weightC 0 (cSquareDist w y)) = fun _ => 0 := by
      funext w; simp [weightC]
    rw [this]
    have hd : dWeightC 0 y z = 0 := by apply ContinuousLinearMap.ext; intro w; simp [dWeightC, weightC]
    rw [hd]; exact hasFDerivAt_const 0 z
  · have heq : (fun w : Fin 3 → ℂ => weightC s (cSquareDist w y)) =
        fun w => ((rate s : ℝ) : ℂ) * Complex.exp (-(cSquareDist w y * ((rate s : ℝ) : ℂ))) := by
      funext w; simp [weightC, hs]
    rw [heq]
    have hcoord (i : Fin 3) :
        HasFDerivAt (fun w : Fin 3 → ℂ => ((y i : ℂ) - w i) ^ 2)
          (((-2 : ℂ) * ((y i : ℂ) - z i)) •
            ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i) z := by
      have hp := (hasFDerivAt_const (y i : ℂ) z).sub
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i).hasFDerivAt (x := z))
      have hsq := hp.pow 2
      refine hsq.congr_fderiv ?_
      apply ContinuousLinearMap.ext; intro h
      simp [ContinuousLinearMap.proj_apply, nsmul_eq_mul]
    have hdist : HasFDerivAt (fun w : Fin 3 → ℂ => cSquareDist w y)
        (∑ i : Fin 3, ((-2 : ℂ) * ((y i : ℂ) - z i)) •
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i) z :=
      HasFDerivAt.fun_sum fun i _ => hcoord i
    have hexp := ((hdist.mul_const ((rate s : ℝ) : ℂ)).neg.cexp).const_mul ((rate s : ℝ) : ℂ)
    refine hexp.congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro h
    simp [dWeightC, weightC, hs, Fin.sum_univ_three, ContinuousLinearMap.proj_apply]; ring

lemma norm_dWeightC_le {s : ℝ} {y : Point} {z : Fin 3 → ℂ} {c M : ℝ}
    (hc : 0 < c) (hre : c ≤ (cSquareDist z y).re)
    (hdist : ∀ i : Fin 3, ‖(y i : ℂ) - z i‖ ≤ M) (hM : 0 ≤ M) :
    ‖dWeightC s y z‖ ≤ 24 * M / c ^ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro h
  change ‖(weightC s (cSquareDist z y) * ((2 * rate s : ℝ) : ℂ)) *
      ∑ i : Fin 3, ((y i : ℂ) - z i) * h i‖ ≤ 24 * M / c ^ 2 * ‖h‖
  have hsum : ‖∑ i : Fin 3, ((y i : ℂ) - z i) * h i‖ ≤ 3 * M * ‖h‖ := by
    calc ‖∑ i : Fin 3, ((y i : ℂ) - z i) * h i‖
        ≤ ∑ i : Fin 3, ‖((y i : ℂ) - z i) * h i‖ := norm_sum_le _ _
      _ = ∑ i : Fin 3, ‖(y i : ℂ) - z i‖ * ‖h i‖ := by simp_rw [norm_mul]
      _ ≤ ∑ _i : Fin 3, M * ‖h‖ :=
          Finset.sum_le_sum fun i _ => mul_le_mul (hdist i) (norm_le_pi_norm h i)
            (norm_nonneg _) hM
      _ = 3 * M * ‖h‖ := by simp; ring
  have hfac : ‖weightC s (cSquareDist z y) * ((2 * rate s : ℝ) : ℂ)‖ ≤ 8 / c ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [rate_nn s])]
    have := norm_rate_mul_weightC_le (s := s) (ζ := cSquareDist z y) hc hre
    calc ‖weightC s (cSquareDist z y)‖ * (2 * rate s)
        = 2 * (rate s * ‖weightC s (cSquareDist z y)‖) := by ring
      _ ≤ 2 * (4 / c ^ 2) := mul_le_mul_of_nonneg_left this (by norm_num)
      _ = 8 / c ^ 2 := by ring
  calc ‖weightC s (cSquareDist z y) * ((2 * rate s : ℝ) : ℂ) *
          ∑ i : Fin 3, ((y i : ℂ) - z i) * h i‖
      = ‖weightC s (cSquareDist z y) * ((2 * rate s : ℝ) : ℂ)‖ *
          ‖∑ i : Fin 3, ((y i : ℂ) - z i) * h i‖ := norm_mul _ _
    _ ≤ (8 / c ^ 2) * (3 * M * ‖h‖) := by gcongr
    _ = 24 * M / c ^ 2 * ‖h‖ := by ring

/-- Holomorphic complex extension of `average v a` on ALL of `ℂ³`. -/
def averageC (v : ℝ → Scalar) (a : ℝ) (z : Fin 3 → ℂ) : ℂ :=
  ∫ y : Point, (v a y * (a ^ 3)⁻¹ : ℂ) * Complex.exp (-(cSquareDist z y * ((rate a : ℝ) : ℂ)))

/-- Holomorphic complex extension of the cutoff defect integral on `B^ℂ_{D(X)/32}(X)`. -/
def defectC (v j : ℝ → Scalar) (a : ℝ) (L : Set Point) (z : Fin 3 → ℂ) : ℂ :=
  ∫ q in Icc (0 : ℝ) a ×ˢ L,
    ((1 / 2 : ℝ) * defect v j q.1 q.2 : ℂ) * weightC q.1 (cSquareDist z q.2)

/-- Local holomorphic extension `uC = mass⁻¹ (averageC - defectC)`. -/
def localExtC (v j : ℝ → Scalar) (a : ℝ) (L : Set Point) (z : Fin 3 → ℂ) : ℂ :=
  (mass⁻¹ : ℂ) * (averageC v a z - defectC v j a L z)

attribute [local instance] Measure.Subtype.measureSpace in
lemma localExtC_eq_real {v j : ℝ → Scalar} {p : Point} {δ a c : ℝ} {K L : Set Point}
    (h : Localized v j p δ K L) (ha : a ∈ Ioo 0 δ) {x : Point}
    (hc : 0 < c) (hsep : ∀ y ∈ L, c ≤ squareDist x y) :
    localExtC v j a L (toC x) = (v 0 x : ℂ) := by
  have : CompactSpace L := isCompact_iff_compactSpace.mp h.shell
  have : IsFiniteMeasure (volume : Measure L) := finite_volume _
  have : IsFiniteMeasure (volume : Measure (Icc (0 : ℝ) a)) := finite_volume _
  have havg : averageC v a (toC x) = (Thermal.average v x a : ℂ) := by
    unfold averageC Thermal.average
    have hpt (y : Point) :
        (v a y * (a ^ 3)⁻¹ : ℂ) * Complex.exp (-(cSquareDist (toC x) y * ((rate a : ℝ) : ℂ))) =
          ((v a y * kernel x a y : ℝ) : ℂ) := by
      simp only [cSquareDist_toC, kernel, Complex.ofReal_mul, Complex.ofReal_exp,
        Complex.ofReal_neg, Complex.ofReal_inv, Complex.ofReal_pow]
      ring
    simp_rw [hpt]
    exact integral_ofReal
  have hdef : defectC v j a L (toC x) = (Thermal.average v x a - v 0 x * mass : ℂ) := by
    unfold defectC
    have hre : ∀ q : ℝ × Point,
        ((1 / 2 : ℝ) * defect v j q.1 q.2 : ℂ) * weightC q.1 (cSquareDist (toC x) q.2) =
          (((1 / 2 : ℝ) * (defect v j q.1 q.2 * weight q.1 (squareDist x q.2)) : ℝ) : ℂ) := by
      intro q
      rw [cSquareDist_toC, weightC_ofReal]
      push_cast; ring
    simp_rw [hre]
    rw [show ((Thermal.average v x a : ℂ) - (v 0 x : ℂ) * (mass : ℂ)) =
          ((Thermal.average v x a - v 0 x * mass : ℝ) : ℂ) by push_cast; rfl]
    refine (integral_ofReal (μ := volume.restrict (Icc (0 : ℝ) a ×ˢ L))
      (f := fun q : ℝ × Point => (1 / 2 : ℝ) * (defect v j q.1 q.2 * weight q.1 (squareDist x q.2)))).trans ?_
    congr 1
    let H : ℝ → Point → ℝ := fun s y =>
      (1 / 2 : ℝ) * (defect v j s y * weight s (squareDist x y))
    have hF_cont : Continuous (fun z : Cylinder a L => weight z.1.val (squareDist x z.2.val)) := by
      apply continuous_iff_continuousAt.mpr
      intro z
      have hwc : ContinuousWithinAt (fun q : ℝ × ℂ => weightC q.1 q.2)
          (Set.univ ×ˢ {ζ : ℂ | c ≤ ζ.re}) (z.1.val, (squareDist x z.2.val : ℂ)) :=
        weightC_continuous_of_re_pos hc _ ⟨trivial, by simpa using hsep z.2.val z.2.property⟩
      have hcomp : Continuous (fun w : Cylinder a L => (w.1.val, (squareDist x w.2.val : ℂ))) :=
        (continuous_subtypeVal.comp continuous_fst).prodMk
          (Complex.continuous_ofReal.comp ((dist_smooth x).continuous.comp
            (continuous_subtypeVal.comp continuous_snd)))
      have hmem : ∀ w : Cylinder a L,
          (w.1.val, (squareDist x w.2.val : ℂ)) ∈ Set.univ ×ˢ {ζ : ℂ | c ≤ ζ.re} :=
        fun w => ⟨trivial, by simpa using hsep w.2.val w.2.property⟩
      have hct : ContinuousAt (fun w : Cylinder a L =>
          (weightC w.1.val (squareDist x w.2.val : ℂ)).re) z := by
        have hcw : ContinuousWithinAt (fun w : Cylinder a L =>
            weightC w.1.val (squareDist x w.2.val : ℂ)) Set.univ z :=
          ContinuousWithinAt.comp
            (g := fun p : ℝ × ℂ => weightC p.1 p.2)
            (f := fun w : Cylinder a L => (w.1.val, (squareDist x w.2.val : ℂ)))
            (t := Set.univ ×ˢ {ζ : ℂ | c ≤ ζ.re})
            hwc hcomp.continuousAt.continuousWithinAt (fun w _ => hmem w)
        exact Complex.continuous_re.continuousAt.comp (by
          rwa [ContinuousWithinAt, nhdsWithin_univ] at hcw)
      exact hct.congr (Eventually.of_forall fun w => by simp [weightC_ofReal])
    let F : C(Cylinder a L, ℝ) := ⟨fun z => weight z.1.val (squareDist x z.2.val), hF_cont⟩
    have hrec := h.reconstruct ha F (fun _ => rfl)
    change (∫ q in Icc (0 : ℝ) a ×ˢ L, H q.1 q.2) = Thermal.average v x a - v 0 x * mass
    rw [← hrec]
    -- Convert `∫ z : Cylinder a L, shellData z * F z` to `∫ q in Icc 0 a ×ˢ L, H q.1 q.2`.
    have hset : (∫ q in Icc (0 : ℝ) a ×ˢ L, H q.1 q.2) =
        ∫ z : Cylinder a L, shellData h ha.2.le z * F z := by
      have heq_m : Measure.map (fun z : Cylinder a L => (z.1.val, z.2.val))
          (volume : Measure (Cylinder a L)) =
          (volume : Measure (ℝ × Point)).restrict (Icc (0 : ℝ) a ×ˢ L) := by
        rw [show (volume : Measure (ℝ × Point)) =
              (volume : Measure ℝ).prod (volume : Measure Point) from Measure.volume_eq_prod ℝ Point,
            ← Measure.prod_restrict]
        have h1 : Measure.map Subtype.val (volume : Measure (Icc (0 : ℝ) a)) =
            (volume : Measure ℝ).restrict (Icc (0 : ℝ) a) := by
          ext t ht
          rw [Measure.map_apply measurable_subtypeVal ht, Measure.restrict_apply ht]
          change Measure.comap Subtype.val (volume : Measure ℝ) (Subtype.val ⁻¹' t) = _
          rw [Measure.comap_apply Subtype.val Subtype.val_injective
              (fun _ hu => (MeasurableEmbedding.subtypeVal isCompact_Icc.measurableSet).measurableSet_image.mpr hu)
              _ (measurable_subtypeVal ht),
            Subtype.image_preimage_coe, inter_comm]
        have h2 : Measure.map Subtype.val (volume : Measure L) =
            (volume : Measure Point).restrict L := by
          ext t ht
          rw [Measure.map_apply measurable_subtypeVal ht, Measure.restrict_apply ht]
          change Measure.comap Subtype.val (volume : Measure Point) (Subtype.val ⁻¹' t) = _
          rw [Measure.comap_apply Subtype.val Subtype.val_injective
              (fun _ hu => (MeasurableEmbedding.subtypeVal h.shell.measurableSet).measurableSet_image.mpr hu)
              _ (measurable_subtypeVal ht),
            Subtype.image_preimage_coe, inter_comm]
        symm
        calc (volume.restrict (Icc (0 : ℝ) a)).prod (volume.restrict L)
            = (Measure.map Subtype.val (volume : Measure (Icc (0 : ℝ) a))).prod
                (Measure.map Subtype.val (volume : Measure L)) :=
              congrArg₂ Measure.prod h1.symm h2.symm
          _ = Measure.map (Prod.map Subtype.val Subtype.val)
                ((volume : Measure (Icc (0 : ℝ) a)).prod (volume : Measure L)) :=
              Measure.map_prod_map _ _ measurable_subtypeVal measurable_subtypeVal
      have hm_emb : MeasurableEmbedding (fun z : Cylinder a L => (z.1.val, z.2.val)) :=
        MeasurableEmbedding.subtypeVal isCompact_Icc.measurableSet |>.prodMap
          (MeasurableEmbedding.subtypeVal h.shell.measurableSet)
      rw [← heq_m, hm_emb.integral_map]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp [shellData, F, H, mul_assoc]
    exact hset
  rw [localExtC, havg, hdef]
  have hm : (mass : ℂ) ≠ 0 := by exact_mod_cast mass_pos.ne'
  field_simp [hm]; ring

/-- For any classical heat solution `u` on `B_R(0) × I`, every point `X ∈ B_R(0)`
and `t ∈ I` admits a holomorphic extension of `u t` on `B^ℂ_{D(X)/32}(X)` with
an explicit uniform bound depending only on `D(X)`, the lag `a`, and the `sup`
bounds of `v`, `defect v j` on the compact cutoff support. -/
theorem local_holomorphic_extension {R : ℝ} {I : Set ℝ} {u : ℝ → Scalar}
    (h : ClassicalOn (openBallR R) I u) (hi : IsOpen I)
    {X : Point} (hX : euclNorm X < R) {t : ℝ} (ht : t ∈ I) :
    ∃ uC : (Fin 3 → ℂ) → ℂ,
      DifferentiableOn ℂ uC (cBall X ((R - euclNorm X) / 32)) ∧
      (∀ x ∈ openBallR R, toC x ∈ cBall X ((R - euclNorm X) / 32) → uC (toC x) = (u t x : ℂ)) := by
  set D : ℝ := R - euclNorm X
  have hD : 0 < D := sub_pos.mpr hX
  let χ : ContDiffBump X := ⟨D / 4, D / 2, by positivity, by linarith⟩
  have hsubB : tsupport (χ : Scalar) ⊆ openBallR R := by
    rw [χ.tsupport_eq]
    intro y hy
    change euclNorm y < R
    have hinf : ‖y - X‖ ≤ D / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
    have heuc : euclNorm (y - X) ≤ √3 * (D / 2) :=
      (euclNorm_le_sqrt3_norm (y - X)).trans (by gcongr)
    have hsq3 : √3 < 2 := by
      rw [← sq_lt_sq₀ (sqrt_nonneg _) (by norm_num : (0 : ℝ) ≤ 2), sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    have htri : euclNorm y ≤ euclNorm X + euclNorm (y - X) := by
      simpa using euclNorm_tri' X (y - X)
    unfold D at heuc; nlinarith
  have hm : lag t ⁻¹' I ∈ 𝓝 (0 : ℝ) :=
    (lag_cont t).continuousAt.preimage_mem_nhds (hi.mem_nhds (by simpa [lag]))
  obtain ⟨δ, hδ, hδ'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hm
  have hlag (s : ℝ) (hs : s ∈ Icc 0 δ) : lag t s ∈ I := by
    apply hδ'
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
    exact hs.2
  have hl := localize (isOpen_openBallR R) hi h (χ.contDiff (n := 2)) χ.hasCompactSupport
    χ.eventuallyEq_one hsubB hδ hlag
  set a : ℝ := δ / 2
  have ha : a ∈ Ioo 0 δ := ⟨half_pos hδ, half_lt_self hδ⟩
  set K : Set Point := tsupport (χ : Scalar)
  set L : Set Point := tsupport (χ : Scalar) \ interior {y | (χ : Scalar) y = 1}
  set v := masked (χ : Scalar) u t
  set j := masked (χ : Scalar) (timeLap u) t
  -- Shell separation in Euclidean distance for all `z ∈ B^ℂ_{D/32}(X)` and `y ∈ L`.
  set c : ℝ := (3 / 64 : ℝ) * D ^ 2
  have hc_pos : 0 < c := by positivity
  have hsep : ∀ z ∈ cBall X (D / 32), ∀ y ∈ L, c ≤ (cSquareDist z y).re := by
    intro z hz y hy
    rw [cSquareDist_re]
    have hz' : normSq (rePt z - X) + normSq (imPt z) < (D / 32) ^ 2 := by
      rw [← cDistSq_eq_normSq]; exact hz
    have him_le : normSq (imPt z) ≤ (D / 32) ^ 2 := by linarith [normSq_nonneg (rePt z - X)]
    have hre_le : euclNorm (rePt z - X) ≤ D / 32 := by
      rw [← sq_le_sq₀ (euclNorm_nonneg _) (by positivity), euclNorm_sq]
      linarith [normSq_nonneg (imPt z)]
    have hy_ge : D / 4 ≤ euclNorm (y - X) := by
      have hnot : y ∉ Metric.ball X (D / 4) := by
        intro hb
        have h1 : ∀ᶠ w in 𝓝 y, (χ : Scalar) w = 1 :=
          Filter.Eventually.mono (Metric.isOpen_ball.mem_nhds hb) fun w hw => χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hw)
        exact hy.2 (mem_interior_iff_mem_nhds.mpr h1)
      have hnorm_ge : D / 4 ≤ ‖y - X‖ := by
        simpa [Metric.mem_ball, dist_eq_norm] using hnot
      exact hnorm_ge.trans (norm_le_euclNorm (y - X))
    have hy_re_ge : (7 / 32 : ℝ) * D ≤ euclNorm (y - rePt z) := by
      have htri : euclNorm (y - X) ≤ euclNorm (y - rePt z) + euclNorm (rePt z - X) := by
        have heq : y - X = (y - rePt z) + (rePt z - X) := by abel
        rw [heq]; exact euclNorm_tri' _ _
      linarith
    have hsq_ge : ((7 / 32 : ℝ) * D) ^ 2 ≤ squareDist (rePt z) y := by
      have : squareDist (rePt z) y = normSq (y - rePt z) := by
        simp [squareDist, normSq, dotProduct, Fin.sum_univ_three, sq]
      rw [this, ← euclNorm_sq]
      exact sq_le_sq' (by linarith [euclNorm_nonneg (y - rePt z)]) hy_re_ge
    unfold c; nlinarith
  have hdist_bd : ∀ z ∈ cBall X (D / 32), ∀ y ∈ K, ∀ i : Fin 3, ‖(y i : ℂ) - z i‖ ≤ D := by
    intro z hz y hy i
    have hz' : ‖z i - (X i : ℂ)‖ ^ 2 ≤ (D / 32) ^ 2 := by
      have hsum : ‖z i - (X i : ℂ)‖ ^ 2 ≤ cDistSq z X := by
        unfold cDistSq
        exact Finset.single_le_sum (fun k _ => sq_nonneg ‖z k - (X k : ℂ)‖) (Finset.mem_univ i)
      exact hsum.trans (le_of_lt hz)
    have hzx : ‖z i - (X i : ℂ)‖ ≤ D / 32 := by
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity)]; exact hz'
    have hyx : ‖(y i : ℂ) - (X i : ℂ)‖ ≤ D / 2 := by
      rw [← Complex.ofReal_sub, Complex.norm_real]
      have hy' : ‖y - X‖ ≤ D / 2 := by
        change y ∈ tsupport (χ : Scalar) at hy
        rw [χ.tsupport_eq] at hy
        simpa [Metric.mem_closedBall, dist_eq_norm] using hy
      exact (norm_le_pi_norm (y - X) i).trans hy'
    calc ‖(y i : ℂ) - z i‖ = ‖((y i : ℂ) - (X i : ℂ)) - (z i - (X i : ℂ))‖ := by ring_nf
      _ ≤ ‖(y i : ℂ) - (X i : ℂ)‖ + ‖z i - (X i : ℂ)‖ := norm_sub_le _ _
      _ ≤ D / 2 + D / 32 := add_le_add hyx hzx
      _ ≤ D := by linarith
  -- Differentiability of `averageC v a` on `cBall X (D / 32)`.
  have havg_diff : DifferentiableOn ℂ (averageC v a) (cBall X (D / 32)) := by
    intro z₀ hz₀
    have hmem : cBall X (D / 32) ∈ 𝓝 z₀ := (isOpen_cBall X (D / 32)).mem_nhds hz₀
    obtain ⟨Cv, hCv⟩ := hl.outer.exists_bound_of_continuousOn
      ((hl.cv.slice (Ioo_subset_Icc_self ha)).continuousOn)
    have hK_fin : (volume : Measure Point) K < ⊤ := hl.outer.measure_lt_top
    -- Uniform bound on `exp(-Re(cSquareDist z y) * rate a)` on `cBall X (D/32) × K`.
    have hexp_bd : ∀ z ∈ cBall X (D / 32), ∀ y ∈ K,
        ‖Complex.exp (-(cSquareDist z y * ((rate a : ℝ) : ℂ)))‖ ≤
          exp ((D / 32) ^ 2 * rate a) := by
      intro z hz y _
      rw [Complex.norm_exp, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero, cSquareDist_re]
      have hz' : normSq (imPt z) ≤ (D / 32) ^ 2 := by
        have hcz : normSq (rePt z - X) + normSq (imPt z) < (D / 32) ^ 2 := by
          rw [← cDistSq_eq_normSq]; exact hz
        linarith [normSq_nonneg (rePt z - X)]
      exact exp_le_exp.mpr (by nlinarith [squareDist_nn (rePt z) y, rate_nn a])
    let F : (Fin 3 → ℂ) → Point → ℂ := fun z y =>
      (v a y * (a ^ 3)⁻¹ : ℂ) * Complex.exp (-(cSquareDist z y * ((rate a : ℝ) : ℂ)))
    let F' : (Fin 3 → ℂ) → Point → (Fin 3 → ℂ) →L[ℂ] ℂ := fun z y =>
      (F z y * ((2 * rate a : ℝ) : ℂ)) •
        ∑ i : Fin 3, ((y i : ℂ) - z i) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i
    set B0 : ℝ := (max Cv 0) * (a ^ 3)⁻¹ * exp ((D / 32) ^ 2 * rate a)
    set B1 : ℝ := B0 * (2 * rate a) * (3 * D)
    have hF_bd : ∀ z ∈ cBall X (D / 32), ∀ y, ‖F z y‖ ≤ K.indicator (fun _ => B0) y := by
      intro z hz y
      by_cases hy : y ∈ K
      · rw [Set.indicator_of_mem hy]
        simp only [F, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (a ^ 3)⁻¹)]
        have hv1 : ‖v a y‖ ≤ max Cv 0 := (hCv y hy).trans (le_max_left _ _)
        calc ‖v a y‖ * (a ^ 3)⁻¹ * ‖Complex.exp (-(cSquareDist z y * ((rate a : ℝ) : ℂ)))‖
            ≤ max Cv 0 * (a ^ 3)⁻¹ * exp ((D / 32) ^ 2 * rate a) := by
              have : 0 ≤ (a ^ 3)⁻¹ := by positivity
              gcongr; exact hexp_bd z hz y hy
          _ = B0 := rfl
      · rw [Set.indicator_of_notMem hy]
        simp [F, (hl.outside a (Ioo_subset_Icc_self ha) y hy).1]
    have hF'_bd : ∀ z ∈ cBall X (D / 32), ∀ y, ‖F' z y‖ ≤ K.indicator (fun _ => B1) y := by
      intro z hz y
      by_cases hy : y ∈ K
      · rw [Set.indicator_of_mem hy]
        apply ContinuousLinearMap.opNorm_le_bound _ (by
          have : 0 ≤ B0 := by positivity
          have : 0 ≤ rate a := rate_nn a
          positivity)
        intro w
        change ‖(F z y * ((2 * rate a : ℝ) : ℂ)) *
            ∑ i : Fin 3, ((y i : ℂ) - z i) * w i‖ ≤ B1 * ‖w‖
        have hsum : ‖∑ i : Fin 3, ((y i : ℂ) - z i) * w i‖ ≤ 3 * D * ‖w‖ := by
          calc ‖∑ i : Fin 3, ((y i : ℂ) - z i) * w i‖
              ≤ ∑ i : Fin 3, ‖(y i : ℂ) - z i‖ * ‖w i‖ :=
                (norm_sum_le _ _).trans (by simp_rw [norm_mul]; rfl)
            _ ≤ ∑ _i : Fin 3, D * ‖w‖ :=
                Finset.sum_le_sum fun i _ => mul_le_mul (hdist_bd z hz y hy i)
                  (norm_le_pi_norm w i) (norm_nonneg _) hD.le
            _ = 3 * D * ‖w‖ := by simp; ring
        have hf0 : ‖F z y‖ ≤ B0 := by simpa [Set.indicator_of_mem hy] using hF_bd z hz y
        calc ‖F z y * ((2 * rate a : ℝ) : ℂ) * ∑ i : Fin 3, ((y i : ℂ) - z i) * w i‖
            = ‖F z y‖ * (2 * rate a) * ‖∑ i : Fin 3, ((y i : ℂ) - z i) * w i‖ := by
              rw [norm_mul, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg (by linarith [rate_nn a])]
          _ ≤ B0 * (2 * rate a) * (3 * D * ‖w‖) := by
              have : 0 ≤ rate a := rate_nn a
              gcongr
          _ = B1 * ‖w‖ := by ring
      · rw [Set.indicator_of_notMem hy]
        have hz0 : F z y = 0 := by simp [F, (hl.outside a (Ioo_subset_Icc_self ha) y hy).1]
        have hF'0 : F' z y = 0 := by apply ContinuousLinearMap.ext; intro w; simp [F', hz0]
        rw [hF'0, norm_zero]
    have hF_deriv : ∀ z ∈ cBall X (D / 32), ∀ y, HasFDerivAt (fun w => F w y) (F' z y) z := by
      intro z _ y
      have hcoord (i : Fin 3) :
          HasFDerivAt (fun w : Fin 3 → ℂ => ((y i : ℂ) - w i) ^ 2)
            (((-2 : ℂ) * ((y i : ℂ) - z i)) •
              ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i) z := by
        have hp := (hasFDerivAt_const (y i : ℂ) z).sub
          ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i).hasFDerivAt (x := z))
        have hsq := hp.pow 2
        refine hsq.congr_fderiv ?_
        apply ContinuousLinearMap.ext; intro w
        simp [ContinuousLinearMap.proj_apply, nsmul_eq_mul]
      have hd : HasFDerivAt (fun w : Fin 3 → ℂ => cSquareDist w y)
          (∑ i : Fin 3, ((-2 : ℂ) * ((y i : ℂ) - z i)) •
            ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i) z :=
        HasFDerivAt.fun_sum fun i _ => hcoord i
      have hexp := ((hd.mul_const ((rate a : ℝ) : ℂ)).neg.cexp).const_mul (v a y * (a ^ 3)⁻¹ : ℂ)
      refine hexp.congr_fderiv ?_
      apply ContinuousLinearMap.ext; intro w
      simp [F', F, Fin.sum_univ_three, ContinuousLinearMap.proj_apply]; ring
    have hF_meas (z : Fin 3 → ℂ) : AEStronglyMeasurable (F z) volume := by
      refine Continuous.aestronglyMeasurable ?_
      have h1 : Continuous (fun y : Point => (v a y : ℂ)) :=
        Complex.continuous_ofReal.comp (hl.cv.slice (Ioo_subset_Icc_self ha))
      have h2 : Continuous (fun y : Point => cSquareDist z y) := by unfold cSquareDist; fun_prop
      exact (h1.mul continuous_const).mul (Complex.continuous_exp.comp (h2.mul continuous_const).neg)
    have hF'_meas : AEStronglyMeasurable (F' z₀) volume := by
      refine Continuous.aestronglyMeasurable ?_
      have h1 : Continuous (F z₀) := by
        have h1' : Continuous (fun y : Point => (v a y : ℂ)) :=
          Complex.continuous_ofReal.comp (hl.cv.slice (Ioo_subset_Icc_self ha))
        have h2' : Continuous (fun y : Point => cSquareDist z₀ y) := by unfold cSquareDist; fun_prop
        exact (h1'.mul continuous_const).mul (Complex.continuous_exp.comp (h2'.mul continuous_const).neg)
      have hlin : Continuous (fun y : Point =>
          ∑ i : Fin 3, ((y i : ℂ) - z₀ i) •
            ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i) := by
        simp_rw [Fin.sum_univ_three]
        fun_prop
      exact (h1.mul continuous_const).smul hlin
    have hint_F : Integrable (F z₀) volume :=
      (integrableOn_const hK_fin.ne).integrable_indicator hl.outer.measurableSet
        |>.mono' (hF_meas z₀) (Eventually.of_forall (hF_bd z₀ hz₀))
    have hint_B1 : Integrable (K.indicator (fun _ => B1)) volume :=
      (integrableOn_const hK_fin.ne).integrable_indicator hl.outer.measurableSet
    exact (hasFDerivAt_integral_of_dominated_of_fderiv_le hmem
      (Eventually.of_forall hF_meas) hint_F hF'_meas
      (Eventually.of_forall fun y z hz => hF'_bd z hz y)
      hint_B1
      (Eventually.of_forall fun y z hz => hF_deriv z hz y)).differentiableAt.differentiableWithinAt
  -- Differentiability of `defectC v j a L` on `cBall X (D / 32)` (single product integral!).
  have hdef_diff : DifferentiableOn ℂ (defectC v j a L) (cBall X (D / 32)) := by
    obtain ⟨Cd, hCd⟩ := (isCompact_Icc.prod hl.shell).exists_bound_of_continuousOn
      (fun q hq => (hl.ch q.1 (Icc_subset_Icc_right ha.2.le hq.1) q.2).continuousWithinAt)
    set Mdef : ℝ := (1 / 2 : ℝ) * max Cd 0
    have hdef_bd (q : ℝ × Point) (hq : q ∈ Icc 0 a ×ˢ L) :
        ‖((1 / 2 : ℝ) * defect v j q.1 q.2 : ℂ)‖ ≤ Mdef := by
      rw [show ((1 / 2 : ℝ) * defect v j q.1 q.2 : ℂ) = (((1 / 2 : ℝ) * defect v j q.1 q.2 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have h1 : |defect v j q.1 q.2| ≤ max Cd 0 := (hCd q hq).trans (le_max_left _ _)
      dsimp only [Mdef]; linarith
    set S : Set (ℝ × Point) := Icc (0 : ℝ) a ×ˢ L
    have hS_meas : MeasurableSet S := isCompact_Icc.measurableSet.prod hl.shell.measurableSet
    have hS_fin : (volume : Measure (ℝ × Point)) S < ⊤ :=
      (isCompact_Icc.prod hl.shell).measure_lt_top
    intro z₀ hz₀
    have hmem : cBall X (D / 32) ∈ 𝓝 z₀ := (isOpen_cBall X (D / 32)).mem_nhds hz₀
    let G : (Fin 3 → ℂ) → (ℝ × Point) → ℂ := fun w q =>
      ((1 / 2 : ℝ) * defect v j q.1 q.2 : ℂ) * weightC q.1 (cSquareDist w q.2)
    let G' : (Fin 3 → ℂ) → (ℝ × Point) → (Fin 3 → ℂ) →L[ℂ] ℂ := fun w q =>
      ((1 / 2 : ℝ) * defect v j q.1 q.2 : ℂ) • dWeightC q.1 q.2 w
    have hG_cont (w : Fin 3 → ℂ) (hw : w ∈ cBall X (D / 32)) : ContinuousOn (G w) S := by
      intro q hq
      have h1 : ContinuousAt (fun q' : ℝ × Point => ((1 / 2 : ℝ) * defect v j q'.1 q'.2 : ℂ)) q := by
        have hr : ContinuousAt (fun q' : ℝ × Point => (1 / 2 : ℝ) * defect v j q'.1 q'.2) q :=
          continuousAt_const.mul (hl.ch q.1 (Icc_subset_Icc_right ha.2.le hq.1) q.2)
        have hc := Complex.continuous_ofReal.continuousAt.comp hr
        exact hc.congr (Eventually.of_forall fun q' => by dsimp; push_cast; rfl)
      have h2 : ContinuousWithinAt (fun q' : ℝ × Point => weightC q'.1 (cSquareDist w q'.2)) S q := by
        have hg : ContinuousWithinAt (fun q' : ℝ × Point => (q'.1, cSquareDist w q'.2)) S q :=
          (continuous_fst.prodMk (by unfold cSquareDist; fun_prop)).continuousWithinAt
        exact ContinuousWithinAt.comp
          (g := fun p : ℝ × ℂ => weightC p.1 p.2)
          (f := fun q' : ℝ × Point => (q'.1, cSquareDist w q'.2))
          (t := Set.univ ×ˢ {ζ : ℂ | c ≤ ζ.re})
          (weightC_continuous_of_re_pos hc_pos (q.1, cSquareDist w q.2)
            ⟨trivial, hsep w hw q.2 hq.2⟩)
          hg (fun q' hq' => ⟨trivial, hsep w hw q'.2 hq'.2⟩)
      exact h1.continuousWithinAt.mul h2
    have hG'_cont (w : Fin 3 → ℂ) (hw : w ∈ cBall X (D / 32)) : ContinuousOn (G' w) S := by
      intro q hq
      have h1 : ContinuousAt (fun q' : ℝ × Point => ((1 / 2 : ℝ) * defect v j q'.1 q'.2 : ℂ)) q := by
        have hr : ContinuousAt (fun q' : ℝ × Point => (1 / 2 : ℝ) * defect v j q'.1 q'.2) q :=
          continuousAt_const.mul (hl.ch q.1 (Icc_subset_Icc_right ha.2.le hq.1) q.2)
        have hc := Complex.continuous_ofReal.continuousAt.comp hr
        exact hc.congr (Eventually.of_forall fun q' => by dsimp; push_cast; rfl)
      have h2 : ContinuousWithinAt (fun q' : ℝ × Point => weightC q'.1 (cSquareDist w q'.2)) S q := by
        have hg : ContinuousWithinAt (fun q' : ℝ × Point => (q'.1, cSquareDist w q'.2)) S q :=
          (continuous_fst.prodMk (by unfold cSquareDist; fun_prop)).continuousWithinAt
        exact ContinuousWithinAt.comp
          (g := fun p : ℝ × ℂ => weightC p.1 p.2)
          (f := fun q' : ℝ × Point => (q'.1, cSquareDist w q'.2))
          (t := Set.univ ×ˢ {ζ : ℂ | c ≤ ζ.re})
          (weightC_continuous_of_re_pos hc_pos (q.1, cSquareDist w q.2)
            ⟨trivial, hsep w hw q.2 hq.2⟩)
          hg (fun q' hq' => ⟨trivial, hsep w hw q'.2 hq'.2⟩)
      have hlin : Continuous (fun q' : ℝ × Point =>
          ∑ i : Fin 3, ((q'.2 i : ℂ) - w i) •
            ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i) := by
        simp_rw [Fin.sum_univ_three]
        fun_prop
      -- `rate q'.1` blows up at `q'.1 = 0`, so bound `rate q'.1 * weightC q'.1 _` directly!
      have hrw_cont : ContinuousWithinAt (fun q' : ℝ × Point =>
          weightC q'.1 (cSquareDist w q'.2) * ((2 * rate q'.1 : ℝ) : ℂ)) S q := by
        by_cases hs : q.1 = 0
        · rw [ContinuousWithinAt, show weightC q.1 (cSquareDist w q.2) * ((2 * rate q.1 : ℝ) : ℂ) = 0
            by simp [weightC, hs]]
          have hbd (q' : ℝ × Point) (hq' : q' ∈ S) :
              ‖weightC q'.1 (cSquareDist w q'.2) * ((2 * rate q'.1 : ℝ) : ℂ)‖ ≤
                (54 / c ^ 3) * q'.1 ^ 2 := by
            by_cases hp0 : q'.1 = 0
            · simp [weightC, hp0]
            · set r := rate q'.1
              have hr_pos : 0 < r := by unfold r rate; positivity
              have hre := hsep w hw q'.2 hq'.2
              have h1 : exp (-((cSquareDist w q'.2).re * r)) ≤ exp (-(c * r)) :=
                exp_le_exp.mpr (by nlinarith)
              have h3 : (c * r / 3) ^ 3 ≤ exp (c * r / 3) ^ 3 := by
                have := add_one_le_exp (c * r / 3)
                exact pow_le_pow_left₀ (by positivity) (by linarith) 3
              rw [← exp_natCast_mul, show ((3 : ℕ) : ℝ) * (c * r / 3) = c * r by norm_num; ring] at h3
              have hcube : (c * r) ^ 3 * exp (-(c * r)) ≤ 27 := by
                have h3' : (c * r) ^ 3 ≤ 27 * exp (c * r) := by linarith
                calc (c * r) ^ 3 * exp (-(c * r)) ≤ (27 * exp (c * r)) * exp (-(c * r)) := by gcongr
                  _ = 27 := by rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
              rw [show weightC q'.1 (cSquareDist w q'.2) =
                    ((r : ℝ) : ℂ) * Complex.exp (-(cSquareDist w q'.2 * ((r : ℝ) : ℂ)))
                  by simp [weightC, hp0, r],
                norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                Real.norm_of_nonneg hr_pos.le, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * r),
                Complex.norm_exp, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
                Complex.ofReal_im, mul_zero, sub_zero]
              have hrq : r * q'.1 ^ 2 = 1 := by unfold r rate; field_simp [hp0]
              have hstep : 2 * r ^ 2 * exp (-(c * r)) ≤ (54 / c ^ 3) * q'.1 ^ 2 := by
                have : 2 * r ^ 2 * exp (-(c * r)) =
                    (2 / c ^ 3) * q'.1 ^ 2 * ((c * r) ^ 3 * exp (-(c * r))) := by
                  have h1' : (c * r) ^ 3 * q'.1 ^ 2 = c ^ 3 * r ^ 2 := by
                    calc (c * r) ^ 3 * q'.1 ^ 2 = c ^ 3 * r ^ 2 * (r * q'.1 ^ 2) := by ring
                      _ = c ^ 3 * r ^ 2 := by rw [hrq, mul_one]
                  calc 2 * r ^ 2 * exp (-(c * r))
                      = (2 / c ^ 3) * (c ^ 3 * r ^ 2) * exp (-(c * r)) := by field_simp [hc_pos.ne']
                    _ = (2 / c ^ 3) * ((c * r) ^ 3 * q'.1 ^ 2) * exp (-(c * r)) := by rw [h1']
                    _ = (2 / c ^ 3) * q'.1 ^ 2 * ((c * r) ^ 3 * exp (-(c * r))) := by ring
                rw [this]
                have hpos_f : 0 ≤ (2 / c ^ 3) * q'.1 ^ 2 := by positivity
                calc (2 / c ^ 3) * q'.1 ^ 2 * ((c * r) ^ 3 * exp (-(c * r)))
                    ≤ (2 / c ^ 3) * q'.1 ^ 2 * 27 := mul_le_mul_of_nonneg_left hcube hpos_f
                  _ = (54 / c ^ 3) * q'.1 ^ 2 := by ring
              calc r * exp (-((cSquareDist w q'.2).re * r)) * (2 * r)
                  ≤ r * exp (-(c * r)) * (2 * r) :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hr_pos.le) (by positivity)
                _ = 2 * r ^ 2 * exp (-(c * r)) := by ring
                _ ≤ (54 / c ^ 3) * q'.1 ^ 2 := hstep
          apply squeeze_zero_norm' (Eventually.mono self_mem_nhdsWithin hbd)
          have ht : Tendsto (fun q' : ℝ × Point => (54 / c ^ 3) * q'.1 ^ 2) (𝓝 q) (𝓝 0) := by
            have hc0 : Continuous (fun q' : ℝ × Point => (54 / c ^ 3) * q'.1 ^ 2) := by fun_prop
            simpa [hs] using hc0.tendsto q
          exact ht.mono_left nhdsWithin_le_nhds
        · have hct : ContinuousAt (fun q' : ℝ × Point =>
              ((rate q'.1 : ℝ) : ℂ) * Complex.exp (-(cSquareDist w q'.2 * ((rate q'.1 : ℝ) : ℂ))) *
                ((2 * rate q'.1 : ℝ) : ℂ)) q := by
            unfold rate cSquareDist; fun_prop (disch := positivity)
          refine hct.continuousWithinAt.congr (fun q' _ => ?_) ?_
          · by_cases hp0 : q'.1 = 0
            · simp [weightC, hp0, rate]
            · simp [weightC, hp0]
          · simp [weightC, hs]
      exact h1.continuousWithinAt.smul (hrw_cont.smul hlin.continuousWithinAt)
    have hG_bd (w : Fin 3 → ℂ) (hw : w ∈ cBall X (D / 32)) :
        ∀ᵐ q ∂(volume.restrict S), ‖G w q‖ ≤ Mdef * c⁻¹ := by
      filter_upwards [ae_restrict_mem hS_meas] with q hq
      rw [show G w q = ((1 / 2 : ℝ) * defect v j q.1 q.2 : ℂ) * weightC q.1 (cSquareDist w q.2) from rfl,
        norm_mul]
      exact mul_le_mul (hdef_bd q hq) (norm_weightC_le hc_pos (hsep w hw q.2 hq.2))
        (norm_nonneg _) (by positivity)
    have hG'_bd (w : Fin 3 → ℂ) (hw : w ∈ cBall X (D / 32)) :
        ∀ᵐ q ∂(volume.restrict S), ‖G' w q‖ ≤ Mdef * (24 * D / c ^ 2) := by
      filter_upwards [ae_restrict_mem hS_meas] with q hq
      rw [show G' w q = ((1 / 2 : ℝ) * defect v j q.1 q.2 : ℂ) • dWeightC q.1 q.2 w from rfl,
        norm_smul]
      exact mul_le_mul (hdef_bd q hq)
        (norm_dWeightC_le hc_pos (hsep w hw q.2 hq.2) (hdist_bd w hw q.2 hq.2.1) hD.le)
        (norm_nonneg _) (by positivity)
    have hG_meas (w : Fin 3 → ℂ) (hw : w ∈ cBall X (D / 32)) :
        AEStronglyMeasurable (G w) (volume.restrict S) :=
      (hG_cont w hw).aestronglyMeasurable hS_meas
    have hG'_meas : AEStronglyMeasurable (G' z₀) (volume.restrict S) :=
      (hG'_cont z₀ hz₀).aestronglyMeasurable hS_meas
    have hint_G : Integrable (G z₀) (volume.restrict S) :=
      (integrableOn_const hS_fin.ne).mono' (hG_meas z₀ hz₀) (hG_bd z₀ hz₀)
    exact (hasFDerivAt_integral_of_dominated_of_fderiv_le hmem
      (Eventually.mono hmem hG_meas) hint_G hG'_meas
      (by filter_upwards [ae_restrict_mem hS_meas] with q hq w hw
          rw [show G' w q = ((1 / 2 : ℝ) * defect v j q.1 q.2 : ℂ) • dWeightC q.1 q.2 w from rfl,
            norm_smul]
          exact mul_le_mul (hdef_bd q hq)
            (norm_dWeightC_le hc_pos (hsep w hw q.2 hq.2) (hdist_bd w hw q.2 hq.2.1) hD.le)
            (norm_nonneg _) (by positivity))
      (integrableOn_const hS_fin.ne)
      (Eventually.of_forall fun q w _ => (hasFDerivAt_weightC q.1 q.2 w).const_mul _)).differentiableAt.differentiableWithinAt
  refine ⟨localExtC v j a L, ?_, ?_⟩
  · exact (havg_diff.sub hdef_diff).const_mul (mass⁻¹ : ℂ)
  · intro x _ hx
    have hsep_x : ∀ y ∈ L, c ≤ squareDist x y := by
      intro y hy
      have := hsep (toC x) hx y hy
      rwa [cSquareDist_toC, Complex.ofReal_re] at this
    rw [localExtC_eq_real hl ha hc_pos hsep_x]
    have hχ1 : (χ : Scalar) x = 1 := by
      apply χ.one_of_mem_closedBall
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hcz : normSq (x - X) + normSq (imPt (toC x)) < (D / 32) ^ 2 := by
        change cDistSq (toC x) X < (D / 32) ^ 2 at hx
        rw [cDistSq_eq_normSq] at hx
        exact hx
      have heuc : euclNorm (x - X) < D / 32 := by
        rw [← sq_lt_sq₀ (euclNorm_nonneg _) (by positivity), euclNorm_sq]
        linarith [normSq_nonneg (imPt (toC x))]
      exact (norm_le_euclNorm (x - X)).trans (le_trans heuc.le (by change D / 32 ≤ D / 4; linarith))
    simp [v, masked, hχ1, lag]

end Heat.Global.RayReach
