module

public import Heat.Flows.FullRank
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


/-- A Euclidean ball in coordinates. The product norm on `Fin 3 → ℝ`
would give a cube. -/
def ball (p : Point) (r : ℝ) :=
  {_q : Point | 0 < r} ∩ {q : Point | (q 0 - p 0)^2 + (q 1 - p 1)^2 + (q 2 - p 2)^2 < r^2}

theorem open_ball (p : Point) (r : ℝ) : IsOpen (ball p r) := by
  unfold ball
  apply IsOpen.inter
  · by_cases h : 0 < r <;> simp [h]
  · exact isOpen_lt (by fun_prop) continuous_const

theorem mem_ball {p : Point} {r : ℝ} (hr : 0 < r) : p ∈ ball p r := by
  simp [ball,hr]

namespace Plane

def H (p : Point) := cos (p 0) + cos (p 1)
def phi (k : ℝ) (p : Point) := H p * exp (k * p 2)
def region := {p : Point | p 0 ∈ Ioo 0 (π/2) ∧ p 1 ∈ Ioo 0 (π/2)}
def D := ball ![1,1,0] (1/4)

theorem ball_region : D ⊆ region := by
  intro p hp
  have h := hp.2
  simp at h
  have hx := sq_nonneg (p 0 - 1)
  have hy := sq_nonneg (p 1 - 1)
  have hz := sq_nonneg (p 2)
  have hx' : p 0 - 1 ∈ Ioo (-(1/4 : ℝ)) (1/4) := by
    constructor <;> nlinarith
  have hy' : p 1 - 1 ∈ Ioo (-(1/4 : ℝ)) (1/4) := by
    constructor <;> nlinarith
  exact ⟨⟨by linarith [hx'.1],by linarith [hx'.2, pi_gt_three]⟩,
    ⟨by linarith [hy'.1],by linarith [hy'.2, pi_gt_three]⟩⟩

lemma good {x : ℝ} (hx : x ∈ Ioo 0 (π/2)) :
    0 < sin x ∧ 0 < cos x ∧ cos x < 1 := by
  have hs := sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2,pi_pos])
  have hc := cos_pos_of_mem_Ioo (x := x) ⟨by linarith [hx.1,pi_pos],hx.2⟩
  exact ⟨hs,hc,by nlinarith [sin_sq_add_cos_sq x]⟩

theorem positive {p : Point} (hp : p ∈ region) : 0 < H p :=
  add_pos (good hp.1).2.1 (good hp.2).2.1

lemma dphi (k : ℝ) : Partials (phi k)
    (fun p => -sin (p 0) * exp (k*p 2)) (fun p => -sin (p 1) * exp (k*p 2))
    (fun p => k * phi k p) := by
  unfold phi H
  constructor <;> funext p <;> apply coordinate_of_deriv <;>
    simp [Function.update] <;> compute_derivative

theorem mode (k : ℝ) : Eigen (phi k) (k^2-1) := by
  refine ⟨by unfold phi H; fun_prop,fun p => ?_⟩
  have h := (dphi k).trace (x := p)
    (r := -cos (p 0) * exp (k*p 2)) (s := -cos (p 1) * exp (k*p 2))
    (t := k^2 * phi k p)
    (by apply coordinate_of_deriv; simp [Function.update]; compute_derivative)
    (by apply coordinate_of_deriv; simp [Function.update]; compute_derivative)
    (by apply coordinate_of_deriv; simp [phi,H,Function.update]; compute_derivative)
  rw [h,phi,H]
  ring

lemma exp₂ (t : ℝ) : exp (2*t) = exp t ^ 2 := by rw [two_mul,exp_add,sq]
lemma exp₃ (t : ℝ) : exp (3*t) = exp t ^ 3 := by
  simpa only [Nat.cast_ofNat] using exp_natCast_mul 3 t

theorem cross_first (i j : ℝ) (p : Point) :
    (gradient (phi i) p ⨯₃ gradient (phi j) p) 0 =
      (i-j) * H p * sin (p 1) * exp ((i+j)*p 2) := by
  rw [(dphi i).grad,(dphi j).grad,cross_apply,add_mul,exp_add]
  simp [phi]
  ring

theorem submersion {i j : ℝ} (hij : i ≠ j) {p : Point} (hp : p ∈ region) :
    regular (phi i) (phi j) p := by
  intro h
  have hc := cross_first i j p
  rw [h,Pi.zero_apply] at hc
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hij) (positive hp).ne')
    (good hp.2).1.ne') (exp_ne_zero _) hc.symm

theorem class_four : Triple D (phi 1) (phi 2) (phi 3) 0 3 8 := by
  have ha := (mode 1).onSet D
  have hb := (mode 2).onSet D
  have hc := (mode 3).onSet D
  norm_num at ha hb hc
  refine ⟨by norm_num,ha,hb,hc,fun p hp => ?_⟩
  apply plane_of_regular (submersion (by norm_num : (1:ℝ) ≠ 2) (ball_region hp))
    (r := -(exp (p 2))^2) (s := 2 * exp (p 2))
  rw [(dphi 1).grad,(dphi 2).grad,(dphi 3).grad]
  funext i
  fin_cases i <;> simp [phi,exp₂,exp₃] <;> ring

def S (p : Point) := sin (p 0)^2 + sin (p 1)^2

def line (h u t : ℝ) : Point :=
  ![u^2 * (t + h^2), u^3 * (t + 2 * h^2), u^4 * (t + 4 * h^2)]

theorem gram_line (p : Point) : gram (phi 1) (phi 2) p = line (H p) (exp (p 2)) (S p) := by
  rw [gram,(dphi 1).grad,(dphi 2).grad,dot₃,dot₃,dot₃]
  funext i
  fin_cases i <;> simp [line,S,phi,exp₂] <;> ring

lemma fibre_labels {D' : Set Point} {p q : Point} (hp : p ∈ region)
    (hq : q ∈ fibre (phi 1) (phi 2) D' p) :
    H q = H p ∧ exp (q 2) = exp (p 2) := by
  have ha := hq.2.1
  have hb := hq.2.2
  simp only [phi,one_mul,exp₂] at ha hb
  have he : exp (q 2) = exp (p 2) := by
    apply mul_left_cancel₀ (mul_ne_zero (positive hp).ne' (exp_ne_zero (p 2)))
    linear_combination hb - exp (q 2) * ha
  rw [he] at ha
  exact ⟨mul_right_cancel₀ (exp_ne_zero _) ha,he⟩

theorem global_le_two {D' : Set Point} {p : Point} (hp : p ∈ region) (hD : p ∈ D') :
    globalRank (phi 1) (phi 2) D' p ≤ 2 := by
  let u := exp (p 2)
  apply rankOn_le_two (self_mem_fibre hD _ _) (v := ![u^2,u^3,u^4])
  · intro h
    have ht := congrFun h 0
    simp [u,exp_ne_zero] at ht
  · intro q hq
    obtain ⟨hh,he⟩ := fibre_labels hp hq
    refine ⟨S q - S p,?_⟩
    rw [gram_line,gram_line,hh,he]
    funext i
    fin_cases i <;> simp [line,u] <;> ring

def curve (p : Point) (t : ℝ) : Point :=
  ![arccos (cos (p 0) + t), arccos (cos (p 1) - t),p 2]

lemma curve_self {p : Point} (hp : p ∈ region) : curve p 0 = p := by
  have h₀ := arccos_cos hp.1.1.le (by linarith [hp.1.2,pi_pos])
  have h₁ := arccos_cos hp.2.1.le (by linarith [hp.2.2,pi_pos])
  funext i
  fin_cases i <;> simp [curve,h₀,h₁]

lemma curve_cont (p : Point) : Continuous (curve p) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [curve] <;> fun_prop

lemma curve_cos {p : Point} (hp : p ∈ region) :
    ∀ᶠ t in 𝓝 (0 : ℝ), cos (curve p t 0) = cos (p 0) + t ∧
      cos (curve p t 1) = cos (p 1) - t := by
  have ha : ContinuousAt (fun t => cos (p 0) + t) (0 : ℝ) := by fun_prop
  have hb : ContinuousAt (fun t => cos (p 1) - t) (0 : ℝ) := by fun_prop
  have ha' : cos (p 0) + 0 ∈ Ioo (-1 : ℝ) 1 := by
    have h := (good hp.1).2
    exact ⟨by linarith [h.1],by linarith [h.2]⟩
  have hb' : cos (p 1) - 0 ∈ Ioo (-1 : ℝ) 1 := by
    have h := (good hp.2).2
    exact ⟨by linarith [h.1],by linarith [h.2]⟩
  filter_upwards [ha (isOpen_Ioo.mem_nhds ha'),hb (isOpen_Ioo.mem_nhds hb')] with t h₁ h₂
  exact ⟨cos_arccos h₁.1.le h₁.2.le,cos_arccos h₂.1.le h₂.2.le⟩

lemma curve_H {p : Point} (hp : p ∈ region) : ∀ᶠ t in 𝓝 (0 : ℝ), H (curve p t) = H p := by
  filter_upwards [curve_cos hp] with t ht
  rw [H,H,ht.1,ht.2]
  ring

lemma curve_fibre {p : Point} (hp : p ∈ region) :
    ∀ᶠ t in 𝓝 (0 : ℝ), phi 1 (curve p t) = phi 1 p ∧ phi 2 (curve p t) = phi 2 p := by
  filter_upwards [curve_H hp] with t ht
  simp only [phi,ht]
  exact ⟨rfl,rfl⟩

lemma curve_change {p : Point} (hp : p ∈ region) :
    ∀ᶠ t in 𝓝 (0 : ℝ), S (curve p t) - S p = 2*t*(cos (p 1) - cos (p 0) - t) := by
  filter_upwards [curve_cos hp] with t ht
  have hx := sin_sq_add_cos_sq (curve p t 0)
  have hy := sin_sq_add_cos_sq (curve p t 1)
  rw [ht.1] at hx
  rw [ht.2] at hy
  unfold S
  linear_combination hx + hy - sin_sq_add_cos_sq (p 0) - sin_sq_add_cos_sq (p 1)

theorem arc_ge_two {D' : Set Point} (ho : IsOpen D') {p : Point} (hp : p ∈ region)
    (hD : p ∈ D') : 2 ≤ arcRank (phi 1) (phi 2) D' p := by
  have hm := curve_in_arc ho hD (curve_self hp)
    (Eventually.of_forall fun _ => (curve_cont p).continuousAt) (curve_fibre hp)
  obtain ⟨l,u,hlu,h⟩ := mem_nhds_iff_exists_Ioo_subset.mp ((hm.and (curve_H hp)).and (curve_change hp))
  obtain ⟨s,hs,hsu⟩ := exists_between hlu.2
  obtain ⟨t,ht,htu⟩ := exists_between hsu
  have hw : ∃ w, w ∈ Ioo l u ∧ 0 < w ∧ cos (p 1) - cos (p 0) ≠ w := by
    by_cases he : cos (p 1) - cos (p 0) = s
    · exact ⟨t,⟨hlu.1.trans (hs.trans ht),htu⟩,hs.trans ht,he.symm ▸ ht.ne⟩
    · exact ⟨s,⟨hlu.1.trans hs,hsu⟩,hs,he⟩
  obtain ⟨w,hw,hw₀,hne⟩ := hw
  obtain ⟨⟨hm',hh⟩,hd⟩ := h hw
  apply two_le_rankOn (mem_connectedComponentIn (self_mem_fibre hD _ _)) hm'
  intro he
  have he₀ := congrFun he 0
  rw [gram_line,gram_line,hh] at he₀
  change exp (p 2)^2 * (S (curve p w) + H p ^ 2) = exp (p 2)^2 * (S p + H p ^ 2) at he₀
  have hs' := add_right_cancel (mul_left_cancel₀ (pow_ne_zero 2 (exp_ne_zero _)) he₀)
  rw [hs',sub_self] at hd
  exact mul_ne_zero (mul_ne_zero (by norm_num) hw₀.ne') (sub_ne_zero.mpr hne) hd.symm

theorem rank_two {p : Point} (hp : p ∈ D) :
    arcRank (phi 1) (phi 2) D p = 2 ∧ globalRank (phi 1) (phi 2) D p = 2 := by
  have h := arcRank_le_globalRank (phi 1) (phi 2) D p
  have hl := arc_ge_two (open_ball _ _) (ball_region hp) hp
  have hu := global_le_two (ball_region hp) hp
  exact ⟨le_antisymm (h.trans hu) hl,le_antisymm hu (hl.trans h)⟩

end Plane
end Heat.Flows
