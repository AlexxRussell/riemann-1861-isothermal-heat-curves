module

public import Heat.Weighted.Witness

@[expose] public section

/-! Connected s-levels in an ordinary Euclidean ball. Interpolate the
height and radius linearly. The horizontal projection of the chord is
then enlarged radially to that interpolated radius. The squared distance
to the centre is bounded by the chord of the two endpoint distances. -/

noncomputable section
namespace Heat.Weighted
open Flows Real Matrix Set Filter
open scoped Topology


def horizontal (p x : Point) := p 0*x 0 + p 1*x 1
def distanceSq (p x : Point) (a : ℝ) := a^2 - 2*horizontal p x + r p^2 + (x 2-p 2)^2
def inflate (x : Point) (a : ℝ) : Point := ![a/r x*x 0,a/r x*x 1,x 2]

variable {p x y : Point} {R a t : ℝ}

lemma ball_criterion : x ∈ ball p R ↔ 0 < R ∧ distanceSq p x (r x) < R^2 := by
  have he : distanceSq p x (r x) = (x 0-p 0)^2+(x 1-p 1)^2+(x 2-p 2)^2 := by
    rw [distanceSq,horizontal,r_sq,r_sq]
    ring
  rw [he]
  rfl

lemma horizontal_pos (hp : R ≤ p 1) (hx : x ∈ ball p R) :
    0 < horizontal p x := by
  obtain ⟨hr,hd⟩ := ball_criterion.mp hx
  have hR : R^2 ≤ r p^2 := by
    rw [r_sq]
    exact (pow_le_pow_left₀ hr.le hp 2).trans (le_add_of_nonneg_left (sq_nonneg _))
  unfold distanceSq at hd
  linarith only [hR,hd,sq_nonneg (r x),sq_nonneg (x 2-p 2)]

lemma horizontal_le (x y : Point) : horizontal x y ≤ r x*r y := by
  have he : (r x*r y)^2 = horizontal x y ^ 2 + (x 0*y 1-x 1*y 0)^2 := by
    rw [mul_pow,r_sq,r_sq,horizontal]
    ring
  have hn : 0 ≤ r x*r y := mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
  have hsq : horizontal x y ^ 2 ≤ (r x*r y)^2 := by
    rw [he]
    exact le_add_of_nonneg_right (sq_nonneg _)
  exact le_of_sq_le_sq hsq hn

lemma chord_radius (ht : t ∈ Icc (0:ℝ) 1) :
    r ((1-t) • x+t • y) ≤ (1-t)*r x+t*r y := by
  have ha : 0 ≤ 1-t := sub_nonneg.mpr ht.2
  have hb : 0 ≤ t := ht.1
  refine le_of_sq_le_sq ?_ (add_nonneg (mul_nonneg ha (sqrt_nonneg _))
    (mul_nonneg hb (sqrt_nonneg _)))
  have h := mul_le_mul_of_nonneg_left (horizontal_le x y)
    (show 0 ≤ 2*((1-t)*t) from mul_nonneg zero_le_two (mul_nonneg ha hb))
  rw [r_sq]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  unfold horizontal at h
  linear_combination h - (1-t)^2 * r_sq x - t^2 * r_sq y

lemma inflate_self (hx : x ∈ upper) : inflate x (r x) = x := by
  funext i
  fin_cases i <;> simp [inflate,div_self (r_pos hx).ne']

lemma radius_inflate (hx : x ∈ upper) (ha : r x ≤ a) : r (inflate x a) = a := by
  have hs : r (inflate x a)^2 = a^2 := by
    rw [r_sq]
    simp only [inflate,Matrix.cons_val,mul_pow,← mul_add,← r_sq]
    field_simp [(r_pos hx).ne']
  exact (sq_eq_sq₀ (sqrt_nonneg _) ((r_pos hx).le.trans ha)).mp hs

lemma inflate_distance (hp : R ≤ p 1) (hx : x ∈ ball p R) (ha : r x ≤ a) :
    distanceSq p (inflate x a) (r (inflate x a)) ≤ distanceSq p x a := by
  have hu := ball_in_upper hp hx
  have he : horizontal p (inflate x a) = a / r x * horizontal p x := by
    simp only [horizontal,inflate,Matrix.cons_val]
    ring
  have hg := le_mul_of_one_le_left (horizontal_pos hp hx).le
    ((one_le_div (r_pos hu)).mpr ha)
  rw [distanceSq,distanceSq,radius_inflate hu ha,he]
  change a^2 - 2*(a / r x * horizontal p x) + r p^2 + (x 2-p 2)^2 ≤ _
  linarith only [hg]

lemma chord_distance (hx : x ∈ ball p R) (hy : y ∈ ball p R) (ht : t ∈ Icc (0:ℝ) 1) :
    distanceSq p ((1-t) • x+t • y) ((1-t)*r x+t*r y) < R^2 := by
  have ha : 0 ≤ 1-t := sub_nonneg.mpr ht.2
  have hb : 0 ≤ t := ht.1
  have h₁ := (ball_criterion.mp hx).2
  have h₂ := (ball_criterion.mp hy).2
  have h : (1-t)*distanceSq p x (r x)+t*distanceSq p y (r y) < R^2 := by
    rcases hb.eq_or_lt with he|he
    · simpa [← he] using h₁
    have e : (1-t)*R^2+t*R^2 = R^2 := by ring
    exact lt_of_lt_of_eq (add_lt_add_of_le_of_lt
      (mul_le_mul_of_nonneg_left h₁.le ha) (mul_lt_mul_of_pos_left h₂ he)) e
  have hg : 0 ≤ (1-t)*t*((r x-r y)^2+(x 2-y 2)^2) :=
    mul_nonneg (mul_nonneg ha hb) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  simp only [distanceSq,horizontal,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at h ⊢
  linear_combination h + hg

def conePath (x y : Point) (t : ℝ) :=
  inflate ((1-t) • x+t • y) ((1-t)*r x+t*r y)

lemma chord_mem (hx : x ∈ ball p R) (hy : y ∈ ball p R) (ht : t ∈ Icc (0:ℝ) 1) :
    (1-t) • x+t • y ∈ ball p R :=
  convex_physical_ball p R hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)

lemma path_valid (hp : R ≤ p 1) (hx : x ∈ ball p R) (hy : y ∈ ball p R)
    (ht : t ∈ Icc (0:ℝ) 1) :
    conePath x y t ∈ ball p R ∧ s (conePath x y t) = (1-t)*s x+t*s y := by
  have hz := chord_mem hx hy ht
  refine ⟨ball_criterion.mpr ⟨hx.1,lt_of_le_of_lt (inflate_distance hp hz (chord_radius ht))
    (chord_distance hx hy ht)⟩,?_⟩
  rw [s,conePath,radius_inflate (ball_in_upper hp hz) (chord_radius ht)]
  simp only [inflate,Matrix.cons_val,Pi.add_apply,Pi.smul_apply,smul_eq_mul,s]
  ring

lemma path_cont (hp : R ≤ p 1) (hx : x ∈ ball p R) (hy : y ∈ ball p R) :
    ContinuousOn (conePath x y) (Icc 0 1) := by
  intro t ht
  have hg : ContinuousAt (fun a : ℝ => (1-a) • x+a • y) t := by fun_prop
  have hu := ball_in_upper hp (chord_mem hx hy ht)
  have hr : ContinuousAt (fun a : ℝ => r ((1-a) • x+a • y)) t :=
    (smooth_r hu).continuousAt.comp (f := fun a : ℝ => (1-a) • x + a • y) hg
  have hq : ContinuousAt (fun a : ℝ => ((1-a)*r x+a*r y) / r ((1-a) • x+a • y)) t :=
    (show ContinuousAt (fun a : ℝ => (1-a)*r x+a*r y) t by fun_prop).div hr (r_pos hu).ne'
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_pi.mpr
  intro i
  fin_cases i
  · exact hq.mul ((continuous_apply 0).continuousAt.comp (f := fun a : ℝ => (1-a) • x + a • y) hg)
  · exact hq.mul ((continuous_apply 1).continuousAt.comp (f := fun a : ℝ => (1-a) • x + a • y) hg)
  · exact (continuous_apply 2).continuousAt.comp (f := fun a : ℝ => (1-a) • x + a • y) hg

def level (B : Set Point) (z : ℝ) := {x ∈ B | s x = z}

theorem level_preconnected (hp : R ≤ p 1) (z : ℝ) : IsPreconnected (level (ball p R) z) := by
  apply isPreconnected_of_forall_pair
  rintro x ⟨hx,hxz⟩ y ⟨hy,hyz⟩
  refine ⟨conePath x y '' Icc 0 1,?_,⟨0,left_mem_Icc.mpr zero_le_one,?_⟩,
    ⟨1,right_mem_Icc.mpr zero_le_one,?_⟩,isPreconnected_Icc.image _ (path_cont hp hx hy)⟩
  · rintro _ ⟨t,ht,rfl⟩
    obtain ⟨hm,hs⟩ := path_valid hp hx hy ht
    exact ⟨hm,by rw [hs,hxz,hyz];ring⟩
  · simp [conePath,inflate_self (ball_in_upper hp hx)]
  · simp [conePath,inflate_self (ball_in_upper hp hy)]

end Heat.Weighted
