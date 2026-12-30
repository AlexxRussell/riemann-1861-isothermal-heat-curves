module

public import Heat.Flows.Submersion
public import Heat.Flows.Rigidity

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Quadratic


/-- A polynomial label of degree at most two has a constant Laplacian.
The quadratic term in the interpolation formula is allowed to vanish. -/
structure OfDegreeTwo (f : Scalar) (d : ℝ) : Prop where
  smooth : ContDiff ℝ 2 f
  lap : ∀ p, laplacian f p = d
  segment : ∀ p q, ∃ c : ℝ, ∀ t : ℝ,
    f ((1-t) • p + t • q) = (1-t) * f p + t * f q - t*(1-t)*c

def TwoRanks (a b : Scalar) (B : Set Point) (p : Point) : Prop :=
  arcRank a b B p = 2 ∧ globalRank a b B p = 2

theorem gram_entries {a ax ay az b bx by₁ bz : Scalar}
    (ha : Partials a ax ay az) (hb : Partials b bx by₁ bz) (p : Point) :
    gram a b p = ![ax p ^ 2 + ay p ^ 2 + az p ^ 2,ax p * bx p + ay p * by₁ p + az p * bz p,
      bx p ^ 2 + by₁ p ^ 2 + bz p ^ 2] := by
  rw [gram,ha.grad,hb.grad,dot₃,dot₃,dot₃]
  simp only [Matrix.cons_val,pow_two]

theorem three_coords {p q : Point} (h : p 0 = q 0) (h' : p 1 = q 1) (h'' : p 2 = q 2) :
    p = q := by
  funext i
  fin_cases i
  · exact h
  · exact h'
  · exact h''

theorem gram_line {a b : Scalar} {x y d : Point} {t : ℝ}
    (h₁ : gram a b y 0 - gram a b x 0 = t * d 0)
    (h₂ : gram a b y 1 - gram a b x 1 = t * d 1)
    (h₃ : gram a b y 2 - gram a b x 2 = t * d 2) :
    gram a b y - gram a b x = t • d := three_coords h₁ h₂ h₃

theorem gram_diff {a b : Scalar} {x y : Point} (h : gram a b y = gram a b x) :
    gram a b y 0 = gram a b x 0 ∧ gram a b y 1 = gram a b x 1 ∧
      gram a b y 2 = gram a b x 2 := ⟨congrFun h 0,congrFun h 1,congrFun h 2⟩

namespace D

def x (p₁ : ℝ) (p : Point) : ℝ := p 0^2 - p₁ * p 2^2

lemma dx (p₁ : ℝ) : Partials (x p₁)
    (fun p => 2*p 0)
    (fun _ => 0)
    (fun p => -2*p₁*p 2) := by
  unfold x
  constructor <;> funext p <;> apply coordinate_of_deriv <;>
    simp [Function.update] <;> compute_derivative

lemma x_data (p₁ : ℝ) : OfDegreeTwo (x p₁) (2*(1-p₁)) := by
  refine ⟨by unfold x; fun_prop,fun p => ?_,fun p q => ?_⟩
  · have h := (dx p₁).trace (x := p)
      (r := 2) (s := 0) (t := -2*p₁)
      (by apply coordinate_of_deriv; simp [Function.update]; compute_derivative)
      (by apply coordinate_of_deriv; exact hasDerivAt_const _ _)
      (by apply coordinate_of_deriv; simp [Function.update]; compute_derivative)
    rw [h]
    ring
  · refine ⟨x p₁ (q-p) - x p₁ 0 - ((x p₁ (q-p) - x p₁ (p-q)) / 2),fun t => ?_⟩
    unfold x
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    ring

def y (q₁ : ℝ) (p : Point) : ℝ := p 1^2 - q₁ * p 2^2

lemma dy (q₁ : ℝ) : Partials (y q₁)
    (fun _ => 0)
    (fun p => 2*p 1)
    (fun p => -2*q₁*p 2) := by
  unfold y
  constructor <;> funext p <;> apply coordinate_of_deriv <;>
    simp [Function.update] <;> compute_derivative

lemma y_data (q₁ : ℝ) : OfDegreeTwo (y q₁) (2*(1-q₁)) := by
  refine ⟨by unfold y; fun_prop,fun p => ?_,fun p q => ?_⟩
  · have h := (dy q₁).trace (x := p)
      (r := 0) (s := 2) (t := -2*q₁)
      (by apply coordinate_of_deriv; exact hasDerivAt_const _ _)
      (by apply coordinate_of_deriv; simp [Function.update]; compute_derivative)
      (by apply coordinate_of_deriv; simp [Function.update]; compute_derivative)
    rw [h]
    ring
  · refine ⟨y q₁ (q-p) - y q₁ 0 - ((y q₁ (q-p) - y q₁ (p-q)) / 2),fun t => ?_⟩
    unfold y
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    ring


lemma gr (p q : ℝ) (z : Point) : gram (x p) (y q) z =
    ![4 * x p z + 4 * p * (p+1) * z 2^2,4*p*q*z 2^2,
      4 * y q z + 4 * q * (q+1) * z 2^2] := by
  rw [gram_entries (dx p) (dy q)]
  apply three_coords <;> simp only [Matrix.cons_val,x,y] <;> ring

theorem ranks {B : Set Point} (ho : IsOpen B) {z : Point} (hz : z ∈ B)
    {p q : ℝ} (hp : p ≠ 0) (hq : q ≠ 0) (hr : regular (x p) (y q) z) :
    TwoRanks (x p) (y q) B z := by
  apply rank_two_by_rigidity ho hz (x_data p).smooth.contDiffAt (y_data q).smooth.contDiffAt
    hr (d := ![4*p*(p+1),4*p*q,4*q*(q+1)])
  · intro h
    have : 4*p*q = 0 := congrFun h 1
    exact (mul_ne_zero (mul_ne_zero (by norm_num) hp) hq) this
  · rintro w ⟨_,hu,hv⟩
    refine ⟨w 2^2 - z 2^2,?_⟩
    apply gram_line <;> simp only [gr,Matrix.cons_val,hu,hv] <;> ring
  intro s hs hc hm hg w hw
  have hZ (v) (h : v ∈ s) : v 2 ^ 2 = z 2 ^ 2 := by
    have he := (gram_diff (hg _ h)).2.1
    simp only [gr,Matrix.cons_val] at he
    exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num) hp) hq) he
  have hX (v) (h : v ∈ s) : v 0 ^ 2 = z 0 ^ 2 := by
    simpa only [x,hZ _ h,sub_left_inj] using (hs h).2.1
  have hY (v) (h : v ∈ s) : v 1 ^ 2 = z 1 ^ 2 := by
    simpa only [y,hZ _ h,sub_left_inj] using (hs h).2.2
  exact three_coords (square_constant hc (continuous_apply 0) hm hX hw)
    (square_constant hc (continuous_apply 1) hm hY hw)
    (square_constant hc (continuous_apply 2) hm hZ hw)

end D

end Quadratic
end Heat.Flows
