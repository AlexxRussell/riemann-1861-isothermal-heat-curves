module

public import Heat.Flows.Plane

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


/-! The rotating exponential submersion in the second global obstruction. -/

namespace Rotor

def a (x : Point) := exp (x 0)*cos (x 2) + exp (x 1)*sin (x 2)
def b (x : Point) := -exp (x 0)*sin (x 2) + exp (x 1)*cos (x 2)
def R (x : Point) := exp (x 0)^2 + exp (x 1)^2

lemma da : Partials a (fun x => exp (x 0)*cos (x 2))
    (fun x => exp (x 1)*sin (x 2)) b := by
  unfold a b
  constructor <;> funext p <;> apply coordinate_of_deriv <;>
    simp [Function.update] <;> compute_derivative

lemma db : Partials b (fun x => -exp (x 0)*sin (x 2))
    (fun x => exp (x 1)*cos (x 2)) (fun x => -a x) := by
  unfold a b
  constructor <;> funext p <;> apply coordinate_of_deriv <;>
    simp [Function.update] <;> compute_derivative

theorem harmonic_a : Eigen a 0 := by
  refine ⟨by unfold a; fun_prop,fun x => ?_⟩
  have h := da.trace (x := x)
    (r := exp (x 0)*cos (x 2)) (s := exp (x 1)*sin (x 2)) (t := -a x)
    (by apply coordinate_of_deriv; simp [Function.update]; compute_derivative)
    (by apply coordinate_of_deriv; simp [Function.update]; compute_derivative)
    (congrFun db.dz x)
  rw [h,a]
  ring

theorem harmonic_b : Eigen b 0 := by
  refine ⟨by unfold b; fun_prop,fun x => ?_⟩
  have h := db.trace (x := x)
    (r := -exp (x 0)*sin (x 2)) (s := exp (x 1)*cos (x 2)) (t := -b x)
    (by apply coordinate_of_deriv; simp [Function.update]; compute_derivative)
    (by apply coordinate_of_deriv; simp [Function.update]; compute_derivative)
    (by apply coordinate_of_deriv; simp [a,b,Function.update]; compute_derivative)
  rw [h,b]
  ring

theorem area (x : Point) : (gradient a x ⨯₃ gradient b x) 2 = exp (x 0)*exp (x 1) := by
  rw [da.grad,db.grad,cross_apply]
  simp only [Matrix.cons_val]
  linear_combination exp (x 0)*exp (x 1)*sin_sq_add_cos_sq (x 2)

theorem det_ne (x : Point) : (gradient a x ⨯₃ gradient b x) 2 ≠ 0 := by
  rw [area]
  positivity

theorem regularity (x : Point) : regular a b x := fun h => det_ne x (congrFun h 2)

lemma radius (x : Point) : a x ^ 2 + b x ^ 2 = R x := by
  unfold a b R
  linear_combination (exp (x 0)^2+exp (x 1)^2)*sin_sq_add_cos_sq (x 2)

lemma radius_pos (x : Point) : 0 < R x := by unfold R; positivity

theorem rotate_back (x : Point) :
    a x * cos (x 2) - b x * sin (x 2) = exp (x 0) ∧
    a x * sin (x 2) + b x * cos (x 2) = exp (x 1) := by
  unfold a b
  constructor
  · linear_combination exp (x 0) * sin_sq_add_cos_sq (x 2)
  · linear_combination exp (x 1) * sin_sq_add_cos_sq (x 2)

def path (x : Point) (t : ℝ) : Point :=
  ![log (a x * cos t - b x * sin t),log (a x * sin t + b x * cos t), t]

lemma path_self (x : Point) : path x (x 2) = x := by
  funext i
  fin_cases i <;> simp [path,(rotate_back x).1,(rotate_back x).2]

lemma path_valid (x : Point) :
    ∀ᶠ t in 𝓝 (x 2), 0 < a x * cos t - b x * sin t ∧
      0 < a x * sin t + b x * cos t := by
  have h₁ : ContinuousAt (fun t => a x * cos t - b x * sin t) (x 2) := by fun_prop
  have h₂ : ContinuousAt (fun t => a x * sin t + b x * cos t) (x 2) := by fun_prop
  exact (continuousAt_const.eventually_lt h₁ (by simp [(rotate_back x).1,exp_pos])).and
    (continuousAt_const.eventually_lt h₂ (by simp [(rotate_back x).2,exp_pos]))

lemma path_cont (x : Point) : ∀ᶠ t in 𝓝 (x 2), ContinuousAt (path x) t := by
  filter_upwards [path_valid x] with t ht
  apply continuousAt_pi.mpr
  intro i
  fin_cases i
  · exact (show ContinuousAt (fun t => a x * cos t - b x * sin t) t by fun_prop).log ht.1.ne'
  · exact (show ContinuousAt (fun t => a x * sin t + b x * cos t) t by fun_prop).log ht.2.ne'
  · exact continuousAt_id

lemma path_fibre (x : Point) : ∀ᶠ t in 𝓝 (x 2), a (path x t) = a x ∧ b (path x t) = b x := by
  filter_upwards [path_valid x] with t ht
  constructor
  · change exp (log _) * cos t + exp (log _) * sin t = a x
    rw [exp_log ht.1,exp_log ht.2]
    linear_combination a x * sin_sq_add_cos_sq t
  · change -exp (log _) * sin t + exp (log _) * cos t = b x
    rw [exp_log ht.1,exp_log ht.2]
    linear_combination b x * sin_sq_add_cos_sq t

lemma gram_trace (x : Point) : gram a b x 0 + gram a b x 2 = 2 * R x := by
  rw [gram,da.grad,db.grad,dot₃,dot₃,dot₃]
  simp only [Matrix.cons_val]
  have h := radius x
  unfold R at *
  linear_combination (exp (x 0)^2+exp (x 1)^2)*sin_sq_add_cos_sq (x 2) + h


def D (x : Point) := a x ^ 2 - b x ^ 2
def E (x : Point) := 2 * a x * b x

lemma imbalance (x : Point) : exp (x 0)^2 - exp (x 1)^2 =
    D x * cos (2 * x 2) - E x * sin (2 * x 2) := by
  rw [← (rotate_back x).1,← (rotate_back x).2,cos_two_mul',sin_two_mul]
  unfold D E
  ring

lemma gram_diag (x : Point) : gram a b x 0 - gram a b x 2 =
    (exp (x 0)^2-exp (x 1)^2)*cos (2*x 2) - D x := by
  rw [gram,da.grad,db.grad,dot₃,dot₃,dot₃,cos_two_mul']
  simp only [Matrix.cons_val]
  unfold D
  ring

lemma gram_off (x : Point) : 2 * gram a b x 1 =
    -(exp (x 0)^2-exp (x 1)^2)*sin (2*x 2) - E x := by
  rw [gram,da.grad,db.grad,dot₃,dot₃,dot₃,sin_two_mul]
  simp only [Matrix.cons_val]
  unfold E
  ring

lemma double_cos (t : ℝ) : cos (4*t) = cos (2*t)^2 - sin (2*t)^2 := by
  rw [show 4*t = 2*(2*t) by ring,cos_two_mul']
lemma double_sin (t : ℝ) : sin (4*t) = 2*sin (2*t)*cos (2*t) := by
  rw [show 4*t = 2*(2*t) by ring,sin_two_mul]

lemma quad_diag (x : Point) : 4 * gram a b x 0 =
    4 * R x - D x + D x * cos (4*x 2) - E x * sin (4*x 2) := by
  have h := gram_diag x
  rw [imbalance x] at h
  rw [double_cos,double_sin]
  linear_combination 2 * gram_trace x + 2 * h + D x * sin_sq_add_cos_sq (2 * x 2)

lemma quad_off (x : Point) : 4 * gram a b x 1 =
    -E x - E x * cos (4*x 2) - D x * sin (4*x 2) := by
  have h := gram_off x
  rw [imbalance x] at h
  rw [double_cos,double_sin]
  linear_combination 2 * h + E x * sin_sq_add_cos_sq (2 * x 2)

def offset (x v : Point) :=
  (v 0 - v 2) * (4 * R x - D x) - v 1 * E x + 8 * v 2 * R x

def coeffC (x v : Point) := (v 0 - v 2) * D x - v 1 * E x
def coeffS (x v : Point) := -(v 0 - v 2) * E x - v 1 * D x

theorem wave (x v : Point) : 4 * (v ⬝ᵥ gram a b x) =
    offset x v + coeffC x v * cos (4*x 2) + coeffS x v * sin (4*x 2) := by
  rw [dot₃]
  unfold offset coeffC coeffS
  linear_combination (v 0 - v 2) * quad_diag x + v 1 * quad_off x + 4 * v 2 * gram_trace x

lemma same_R {x y : Point} (ha : a y = a x) (hb : b y = b x) : R y = R x := by
  rw [← radius,← radius,ha,hb]

theorem wave_path (x v : Point) : ∀ᶠ t in 𝓝 (x 2), 4 * (v ⬝ᵥ gram a b (path x t)) =
    offset x v + coeffC x v * cos (4*t) + coeffS x v * sin (4*t) := by
  filter_upwards [path_fibre x] with t ht
  rw [wave]
  unfold offset coeffC coeffS D E
  rw [same_R ht.1 ht.2,ht.1,ht.2]
  rfl

theorem wave_unique {c u v z k : ℝ}
    (h : ∀ᶠ t in 𝓝 z, c + u * cos (4*t) + v * sin (4*t) = k) : u = 0 ∧ v = 0 := by
  have hd : ∀ᶠ t in 𝓝 z, -4 * u * sin (4*t) + 4 * v * cos (4*t) = 0 := by
    filter_upwards [eventually_eventually_nhds.mpr h] with t ht
    have h₁ : HasDerivAt (fun s => c + u * cos (4*s) + v * sin (4*s))
        (-4 * u * sin (4*t) + 4 * v * cos (4*t)) t := by compute_derivative
    exact h₁.unique ((hasDerivAt_const t k).congr_of_eventuallyEq ht)
  have h₂ : HasDerivAt (fun s => -4 * u * sin (4*s) + 4 * v * cos (4*s))
      (-16 * u * cos (4*z) - 16 * v * sin (4*z)) z := by compute_derivative
  have he := h₂.unique ((hasDerivAt_const z 0).congr_of_eventuallyEq hd)
  have hf := hd.self_of_nhds
  have hu := sin_sq_add_cos_sq (4*z)
  constructor
  · linear_combination -sin (4*z)/4 * hf - cos (4*z)/16 * he - u * hu
  · linear_combination cos (4*z)/4 * hf - sin (4*z)/16 * he - v * hu

lemma wave_normal {x v : Point}
    (h : ∀ᶠ t in 𝓝 (x 2), v ⬝ᵥ gram a b (path x t) = v ⬝ᵥ gram a b x) :
    v 0 = v 2 ∧ v 1 = 0 := by
  have hc : ∀ᶠ t in 𝓝 (x 2), offset x v + coeffC x v * cos (4*t) +
      coeffS x v * sin (4*t) = 4 * (v ⬝ᵥ gram a b x) := by
    filter_upwards [wave_path x v,h] with t ht ht'
    rw [←ht,ht']
  obtain ⟨h₁,h₂⟩ := wave_unique hc
  unfold coeffC coeffS at *
  have hpos : D x ^ 2 + E x ^ 2 ≠ 0 := by
    have hr := pow_ne_zero 2 (radius_pos x).ne'
    rw [← radius] at hr
    convert hr using 2
    unfold D E
    ring
  constructor
  · apply mul_right_cancel₀ hpos
    linear_combination D x * h₁ - E x * h₂
  · apply mul_right_cancel₀ hpos
    linear_combination -E x * h₁ - D x * h₂

/-- The Gram curve has exactly the trace relation on every local component.
The same is true on the entire fibre. -/
theorem rank_three {B : Set Point} (ho : IsOpen B) {x : Point} (hx : x ∈ B) :
    arcRank a b B x = 3 ∧ globalRank a b B x = 3 := by
  have h₁ : 3 ≤ arcRank a b B x := by
    apply three_le_of_normals (mem_connectedComponentIn (self_mem_fibre hx a b))
      (d := ![1,0,-1]) (e := ![0,1,0])
    · intro he
      norm_num [cross_apply] at he
    intro v hv
    have h := curve_in_arc ho hx (path_self x) (path_cont x) (path_fibre x)
    obtain ⟨hv₁,hv₂⟩ := wave_normal (v := v) (x := x) (h.mono fun _ ht => hv _ ht)
    simp only [dot₃,Matrix.cons_val,hv₁,hv₂]
    constructor <;> ring
  have h₂ : globalRank a b B x ≤ 3 := by
    apply rankOn_le_three (self_mem_fibre hx a b) (v := ![1,0,1])
    · intro he
      norm_num at he
    rintro y ⟨_,hy,hz⟩
    simp only [dot₃,Matrix.cons_val,one_mul,zero_mul,add_zero,gram_trace,same_R hy hz]
  have := arcRank_le_globalRank a b B x
  omega


lemma cross_exact (x : Point) :
    gradient a x ⨯₃ gradient b x = ![-exp (x 1)^2,exp (x 0)^2,exp (x 0)*exp (x 1)] := by
  funext i
  fin_cases i
  · change (gradient a x ⨯₃ gradient b x) 0 = -exp (x 1)^2
    rw [da.grad,db.grad,cross_apply]
    simp only [Matrix.cons_val]
    linear_combination -exp (x 1) * (rotate_back x).2
  · change (gradient a x ⨯₃ gradient b x) 1 = exp (x 0)^2
    rw [da.grad,db.grad,cross_apply]
    simp only [Matrix.cons_val]
    linear_combination exp (x 0) * (rotate_back x).1
  · exact area x

theorem cross_bound (x : Point) : 3/4 * R x ^ 2 ≤
    (gradient a x ⨯₃ gradient b x) ⬝ᵥ (gradient a x ⨯₃ gradient b x) := by
  rw [cross_exact,dot₃]
  simp only [Matrix.cons_val]
  unfold R
  linarith only [sq_nonneg (exp (x 0)^2-exp (x 1)^2)]

def H (x : Point) := a x - b x

lemma harmonic_H : Eigen H 0 := by
  refine ⟨by unfold H a b; fun_prop,fun x => ?_⟩
  have h := lap_linear harmonic_a.1 harmonic_b.1 1 (-1) x
  simp only [harmonic_a.2,harmonic_b.2,one_mul,neg_mul,← sub_eq_add_neg,zero_mul] at h
  rw [zero_mul]
  exact h.trans (by ring)

lemma dR : Partials R (fun x => 2*exp (x 0)^2) (fun x => 2*exp (x 1)^2) (fun _ => 0) := by
  unfold R
  constructor <;> funext p <;> apply coordinate_of_deriv <;>
    simp [Function.update] <;> compute_derivative

lemma eigen_R : Eigen R 4 := by
  refine ⟨by unfold R; fun_prop,fun x => ?_⟩
  have h := dR.trace (x := x)
    (r := 4*exp (x 0)^2) (s := 4*exp (x 1)^2) (t := 0)
    (by apply coordinate_of_deriv; simp [Function.update]; compute_derivative)
    (by apply coordinate_of_deriv; simp [Function.update]; compute_derivative)
    (by apply coordinate_of_deriv; exact hasDerivAt_const _ _)
  rw [h,R]
  ring

lemma dH (x : Point) : gradient H x = gradient a x - gradient b x := by
  have h := grad_linear (harmonic_a.1.differentiable (by decide))
    (harmonic_b.1.differentiable (by decide)) 1 (-1) x
  unfold H
  simpa only [one_mul,neg_mul,one_smul,neg_smul,sub_eq_add_neg] using h

lemma witness_area (x : Point) :
    (gradient H x ⨯₃ gradient R x) 2 = 2 * (a x + b x) * exp (x 0) * exp (x 1) := by
  rw [dH,da.grad,db.grad,dR.grad,cross_apply]
  simp only [Pi.sub_apply,Matrix.cons_val]
  unfold a b
  ring

lemma local_positive {x : Point} (hx : x ∈ ball 0 (π/4)) : 0 < a x + b x := by
  have hz : (x 2)^2 < (π/4)^2 := by
    have h := hx.2
    simp only [Set.mem_ofPred_eq,Pi.zero_apply,sub_zero] at h
    linarith [sq_nonneg (x 0),sq_nonneg (x 1)]
  have hl : -(π/4) < x 2 := by nlinarith [pi_pos]
  have hr : x 2 < π/4 := by nlinarith [pi_pos]
  have h₁ := cos_pos_of_mem_Ioo (show x 2 + π/4 ∈ Ioo (-(π/2)) (π/2) from
    ⟨by linarith [pi_pos],by linarith⟩)
  have h₂ := cos_pos_of_mem_Ioo (show x 2 - π/4 ∈ Ioo (-(π/2)) (π/2) from
    ⟨by linarith,by linarith [pi_pos]⟩)
  rw [cos_add,sin_pi_div_four,cos_pi_div_four] at h₁
  rw [cos_sub,sin_pi_div_four,cos_pi_div_four] at h₂
  have hu : 0 < cos (x 2) - sin (x 2) := by
    rw [← sub_mul] at h₁
    exact pos_of_mul_pos_left h₁ (by positivity)
  have hv : 0 < cos (x 2) + sin (x 2) := by
    rw [← add_mul] at h₂
    exact pos_of_mul_pos_left h₂ (by positivity)
  unfold a b
  linarith only [mul_pos (exp_pos (x 0)) hu,mul_pos (exp_pos (x 1)) hv]

def temperature (t : ℝ) (x : Point) := H x + exp (4*t) * R x

theorem local_heat : Caloric temperature ∧
    ∀ I : Set ℝ, IsOpen I → I.Nonempty → ∀ x ∈ ball 0 (π/4), Spanning temperature I x := by
  have h := two_modes harmonic_H eigen_R (by norm_num)
  simp only [zero_mul,exp_zero,one_mul] at h
  refine ⟨h.1,fun I ho hi x hx => h.2 I ho hi x ?_⟩
  intro he
  have hn : 0 < (gradient H x ⨯₃ gradient R x) 2 := by
    rw [witness_area]
    have := local_positive hx
    positivity
  exact hn.ne' (congrFun he 2)

theorem basic_temperature (t : ℝ) {x y : Point} (ha : a y = a x) (hb : b y = b x) :
    temperature t y = temperature t x := by
  unfold temperature H
  rw [ha,hb,same_R ha hb]

end Rotor
end Heat.Flows
