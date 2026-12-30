module

public import Heat.Mixed.Expansion

@[expose] public section

/-! The equations for the six even coefficients and each of the three
groups of odd coefficients. -/

noncomputable section
namespace Heat.Normal
open MvPolynomial

structure Row (a b c s u d A P Q : ℝ) : Prop where
  pure : 4*(s-4*a)*A = d*a^2
  left : 2*(s-2*a-2*b)*P = d*a*b
  right : 2*(s-2*a-2*c)*Q = d*a*c
  trace : 12*A + 2*P + 2*Q = (d-12*u*(s-2*a))*a

structure Rows (a b c s u d A B E P Q R : ℝ) : Prop where
  x : Row a b c s u d A P Q
  y : Row b c a s u d B R P
  z : Row c a b s u d E Q R

structure OddRow (a b c s X Y Z : ℝ) : Prop where
  left : (s-3*a-b)*X = 0
  right : (s-a-3*b)*Y = 0
  mixed : (s-a-b-2*c)*Z = 0
  trace : 3*X + 3*Y + Z = 0

variable {a b c s u d : ℝ} {h : Poly}

lemma Weights.coeff_weight (w : Weights a b c s u d h) (i j k : ℕ) :
    4*(s-i*a-j*b-k*c)*coeff3 h i j k = d*(D a b c^2).coeff (idx i j k) := by
  have e := w.weight
  rw [← map_ofNat (C : ℝ →+* Poly) 4,← map_ofNat (C : ℝ →+* Poly) 2,← map_mul] at e
  have he := congrArg (fun p : Poly => p.coeff (idx i j k)) e
  simp only [coeffMinus,coeff_C_mul,coeff_G_D] at he
  unfold coeff3 at *
  linear_combination he

lemma Weights.coeff_trace (w : Weights a b c s u d h) (i j k : ℕ) :
    (i+1:ℝ)*(i+2)*coeff3 h (i+2) j k +
      (j+1:ℝ)*(j+2)*coeff3 h i (j+2) k + (k+1:ℝ)*(k+2)*coeff3 h i j (k+2) =
      (d-12*u*s)*(D a b c).coeff (idx i j k) +
      (24*u)*(D (a^2) (b^2) (c^2)).coeff (idx i j k) := by
  rw [← coeff_L,w.lap,coeffPlus,coeff_C_mul,coeff_C_mul,w.rel]
  ring

lemma Weights.rows (w : Weights a b c s u d h) :
    Rows a b c s u d (coeff3 h 4 0 0) (coeff3 h 0 4 0) (coeff3 h 0 0 4)
      (coeff3 h 2 2 0) (coeff3 h 2 0 2) (coeff3 h 0 2 2) := by
  have e₁ := w.coeff_weight 4 0 0
  have e₂ := w.coeff_weight 0 4 0
  have e₃ := w.coeff_weight 0 0 4
  have e₄ := w.coeff_weight 2 2 0
  have e₅ := w.coeff_weight 2 0 2
  have e₆ := w.coeff_weight 0 2 2
  have h₁ := w.coeff_trace 2 0 0
  have h₂ := w.coeff_trace 0 2 0
  have h₃ := w.coeff_trace 0 0 2
  norm_num [D_sq_monomial,coeffPlus,coeff_monomial] at e₁ e₂ e₃ e₄ e₅ e₆
  norm_num [D_monomial,coeffPlus,coeff_monomial] at h₁ h₂ h₃
  refine ⟨⟨e₁,?_,?_,?_⟩,⟨e₂,?_,?_,?_⟩,⟨e₃,?_,?_,?_⟩⟩
  · linear_combination e₄/2
  · linear_combination e₅/2
  · linear_combination h₁
  · linear_combination e₆/2
  · linear_combination e₄/2
  · linear_combination h₂
  · linear_combination e₅/2
  · linear_combination e₆/2
  · linear_combination h₃

lemma Weights.xy (w : Weights a b c s u d h) :
    OddRow a b c s (coeff3 h 3 1 0) (coeff3 h 1 3 0) (coeff3 h 1 1 2) := by
  have e₁ := w.coeff_weight 3 1 0
  have e₂ := w.coeff_weight 1 3 0
  have e₃ := w.coeff_weight 1 1 2
  have e₄ := w.coeff_trace 1 1 0
  norm_num [D_sq_monomial,coeffPlus,coeff_monomial] at e₁ e₂ e₃
  norm_num [D_monomial,coeffPlus,coeff_monomial] at e₄
  exact ⟨by linear_combination (mul_eq_zero.mpr e₁),by linear_combination (mul_eq_zero.mpr e₂),by linear_combination (mul_eq_zero.mpr e₃),
    by linear_combination e₄/2⟩

lemma Weights.xz (w : Weights a b c s u d h) :
    OddRow a c b s (coeff3 h 3 0 1) (coeff3 h 1 0 3) (coeff3 h 1 2 1) := by
  have e₁ := w.coeff_weight 3 0 1
  have e₂ := w.coeff_weight 1 0 3
  have e₃ := w.coeff_weight 1 2 1
  have e₄ := w.coeff_trace 1 0 1
  norm_num [D_sq_monomial,coeffPlus,coeff_monomial] at e₁ e₂ e₃
  norm_num [D_monomial,coeffPlus,coeff_monomial] at e₄
  exact ⟨by linear_combination (mul_eq_zero.mpr e₁),by linear_combination (mul_eq_zero.mpr e₂),by linear_combination (mul_eq_zero.mpr e₃),
    by linear_combination e₄/2⟩

lemma Weights.yz (w : Weights a b c s u d h) :
    OddRow b c a s (coeff3 h 0 3 1) (coeff3 h 0 1 3) (coeff3 h 2 1 1) := by
  have e₁ := w.coeff_weight 0 3 1
  have e₂ := w.coeff_weight 0 1 3
  have e₃ := w.coeff_weight 2 1 1
  have e₄ := w.coeff_trace 0 1 1
  norm_num [D_sq_monomial,coeffPlus,coeff_monomial] at e₁ e₂ e₃
  norm_num [D_monomial,coeffPlus,coeff_monomial] at e₄
  exact ⟨by linear_combination (mul_eq_zero.mpr e₁),by linear_combination (mul_eq_zero.mpr e₂),by linear_combination (mul_eq_zero.mpr e₃),
    by linear_combination e₄/2⟩

end Heat.Normal
