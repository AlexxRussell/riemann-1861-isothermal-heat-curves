module

public import Heat.Flows.Inverse
public import Heat.Flows.Plane
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Separation

def D := ball ![0,π,0] 4
def k := √13 / 2
def ε : ℝ := 1/100
def a (p : Point) := exp (p 0) * cos (p 1)
def b (p : Point) := exp (2*p 0) * sin (p 1) + ε * exp (k*p 0) * sin (p 1/2)
def u (t : ℝ) (p : Point) := a p + exp (3*t) * b p

theorem k_sq : k^2 = 13/4 := by
  unfold k
  rw [div_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 13)]
  norm_num

theorem k_bounds : 3/2 < k ∧ k < 2 := by
  have hk : 0 < k := by unfold k; positivity
  constructor <;> nlinarith [k_sq]

theorem coordinates {p : Point} (hp : p ∈ D) :
    -4 < p 0 ∧ p 0 < 4 ∧ π-4 < p 1 ∧ p 1 < π+4 := by
  have h := hp.2
  simp at h
  have h₀ := sq_nonneg (p 0)
  have h₁ := sq_nonneg (p 1 - π)
  have h₂ := sq_nonneg (p 2)
  refine ⟨?_,?_,?_,?_⟩ <;> nlinarith

lemma da : Partials a a (fun p => -exp (p 0) * sin (p 1)) (fun _ => 0) := by
  unfold a
  constructor <;> funext p <;> apply coordinate_of_deriv <;>
    simp [Function.update] <;> compute_derivative

lemma db : Partials b
    (fun p => 2 * exp (2*p 0) * sin (p 1) + ε*k * exp (k*p 0) * sin (p 1/2))
    (fun p => exp (2*p 0) * cos (p 1) + ε/2 * exp (k*p 0) * cos (p 1/2))
    (fun _ => 0) := by
  unfold b
  constructor <;> funext p <;> apply coordinate_of_deriv <;>
    simp [Function.update] <;> compute_derivative

theorem mode_a : Eigen a 0 := by
  refine ⟨by unfold a; fun_prop,fun p => ?_⟩
  have h := da.trace (x := p) (r := a p) (s := -a p) (t := 0)
    (congrFun da.dx p)
    (by apply coordinate_of_deriv; simp [Function.update,a]; compute_derivative)
    (by simp [coordinate])
  rw [h]
  ring

theorem mode_b : Eigen b 3 := by
  refine ⟨by unfold b; fun_prop,fun p => ?_⟩
  have h := db.trace (x := p)
    (r := 4 * exp (2*p 0) * sin (p 1) + ε*k^2*exp (k*p 0)*sin (p 1/2))
    (s := -exp (2*p 0) * sin (p 1) - ε/4*exp (k*p 0)*sin (p 1/2)) (t := 0)
    (by apply coordinate_of_deriv; simp [Function.update]; compute_derivative)
    (by apply coordinate_of_deriv; simp [Function.update]; compute_derivative)
    (by simp [coordinate])
  rw [h,b,k_sq]
  ring

def perturb (y : ℝ) := cos y * cos (y/2) / 2 + k * (sin y * sin (y/2))

lemma perturb_bound (y : ℝ) : |perturb y| ≤ 5/2 := by
  have h₁ : |cos y * cos (y/2)| ≤ 1 := by
    rw [abs_mul]
    simpa using mul_le_mul (abs_cos_le_one y) (abs_cos_le_one (y/2)) (abs_nonneg _) zero_le_one
  have h₂ : |sin y * sin (y/2)| ≤ 1 := by
    rw [abs_mul]
    simpa using mul_le_mul (abs_sin_le_one y) (abs_sin_le_one (y/2)) (abs_nonneg _) zero_le_one
  have hk : 0 ≤ k := by linarith [k_bounds.1]
  unfold perturb
  apply (abs_add_le _ _).trans
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),abs_mul k,abs_of_nonneg hk]
  nlinarith [k_bounds.2]

lemma factor_bound {x : ℝ} (hx : -4 < x) : exp ((k-2)*x) < 9 := by
  have ht : (k-2)*x < 2 := by nlinarith [k_bounds.1,k_bounds.2]
  apply (exp_lt_exp.mpr ht).trans
  have h : exp 2 = exp 1 ^ 2 := by simpa using Plane.exp₂ 1
  rw [h]
  nlinarith [exp_one_lt_three,exp_pos 1]

lemma factor (x : ℝ) : exp (k*x) = exp (2*x) * exp ((k-2)*x) := by
  rw [← exp_add]
  congr 1
  ring

theorem jacobian (p : Point) :
    (gradient a p ⨯₃ gradient b p) 2 =
      exp (3*p 0) * (1 + sin (p 1)^2 + ε * exp ((k-2)*p 0) * perturb (p 1)) := by
  rw [da.grad,db.grad,cross_apply]
  have he : exp (3*p 0) = exp (p 0) * exp (2*p 0) := by rw [← exp_add]; congr 1; ring
  simp only [Matrix.cons_val,a,he,factor,perturb]
  linear_combination exp (p 0) * exp (2*p 0) * sin_sq_add_cos_sq (p 1)

theorem uniform_bound {p : Point} (hp : p ∈ D) :
    exp (3*p 0) * (31/40) ≤ (gradient a p ⨯₃ gradient b p) 2 := by
  rw [jacobian]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  have h := (abs_le.mp (perturb_bound (p 1))).1
  have hf := factor_bound (coordinates hp).1
  unfold ε
  nlinarith [exp_pos ((k-2)*p 0),sq_nonneg (sin (p 1))]

theorem positive {p : Point} (hp : p ∈ D) : (gradient a p ⨯₃ gradient b p) 2 ≠ 0 :=
  ne_of_gt (lt_of_lt_of_le (by positivity) (uniform_bound hp))

theorem submersion {p : Point} (hp : p ∈ D) : regular a b p :=
  fun he => positive hp (congrFun he 2)

theorem heat : Caloric u ∧ ∀ I : Set ℝ, IsOpen I → I.Nonempty → ∀ p ∈ D, Spanning u I p := by
  have h := two_modes mode_a mode_b (by norm_num)
  simp only [zero_mul,exp_zero,one_mul] at h
  exact ⟨h.1,fun I ho hi p hp => h.2 I ho hi p (submersion hp)⟩

theorem local_one (p : Point) : arcRank a b D p = 1 := by
  have hg : basicOnArcs a b D (gram a b) := by
    apply vertical_basic (fun x _ => mode_a.1.contDiffAt) (fun x _ => mode_b.1.contDiffAt)
      (fun _ hx => positive hx)
    intro x z
    simp [gram,da.grad,db.grad,a,b]
  apply rankOn_one
  intro x hx y hy
  have hx' : x ∈ fibre a b D p := connectedComponentIn_subset _ _ hx
  have hy' : y ∈ fibre a b D p := connectedComponentIn_subset _ _ hy
  by_cases hp : p ∈ D
  · exact hg p hp x hx y hy
  · have hn : p ∉ fibre a b D p := fun h => hp h.1
    rw [connectedComponentIn_eq_empty hn] at hx
    exact hx.elim

def p₀ : Point := ![0,0,0]
def p₁ : Point := ![0,2*π,0]
def p₂ : Point := ![0,π,0]

lemma p₀_mem : p₀ ∈ D := by
  simp [p₀,D,ball]
  nlinarith [pi_pos,pi_lt_four]

lemma p₁_mem : p₁ ∈ D := by
  simp [p₁,D,ball]
  nlinarith [pi_pos,pi_lt_four]

lemma p₂_mem : p₂ ∈ D := mem_ball (by norm_num)

lemma half_cos (y : ℝ) : cos y = 2 * cos (y/2)^2 - 1 := by
  simpa only [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] using cos_two_mul (y/2)

lemma half_sin (y : ℝ) : sin y = 2 * sin (y/2) * cos (y/2) := by
  simpa only [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] using sin_two_mul (y/2)

theorem first_fibre {p : Point} (hp : p ∈ D) :
    (a p = 1 ∧ b p = 0) ↔ (p 0 = 0 ∧ (p 1 = 0 ∨ p 1 = 2*π)) := by
  constructor
  · rintro ⟨ha,hb⟩
    have hy : 0 < cos (p 1) := by
      apply pos_of_mul_pos_right _ (exp_pos (p 0)).le
      change 0 < a p
      rw [ha]
      norm_num
    have hsq : 1 < 2*cos (p 1/2)^2 := by linarith [half_cos (p 1)]
    have hfact : exp (2 * p 0) * sin (p 1/2) *
        (2 * cos (p 1/2) + ε * exp ((k-2)*p 0)) = 0 := by
      rw [b,half_sin (p 1),factor] at hb
      linear_combination hb
    have hne : 2 * cos (p 1/2) + ε * exp ((k-2)*p 0) ≠ 0 := by
      intro he
      unfold ε at he
      have hu := factor_bound (coordinates hp).1
      have hl := exp_pos ((k-2)*p 0)
      have h₁ : -(1/2:ℝ) < cos (p 1/2) := by linarith
      have h₂ : cos (p 1/2) < 1/2 := by linarith
      nlinarith
    have hs := (mul_eq_zero.mp ((mul_eq_zero.mp hfact).resolve_right hne)).resolve_left
      (exp_ne_zero _)
    have hc : cos (p 1) = 1 := by
      nlinarith [half_cos (p 1),sin_sq_add_cos_sq (p 1/2)]
    have hx : exp (p 0) = 1 := by simpa only [a,hc,mul_one] using ha
    refine ⟨exp_injective (hx.trans exp_zero.symm),?_⟩
    obtain ⟨_,_,h₁,h₂⟩ := coordinates hp
    by_cases h : p 1/2 < π
    · have hz := (sin_eq_zero_iff_of_lt_of_lt (by linarith [pi_gt_three]) h).mp hs
      left; linarith
    · have hs' : sin (p 1 / 2 - π) = 0 := by rw [sin_sub_pi,hs,neg_zero]
      have hz := (sin_eq_zero_iff_of_lt_of_lt (x := p 1/2 - π)
        (by linarith [pi_pos]) (by linarith [pi_gt_three])).mp hs'
      right; linarith
  · rintro ⟨hx,hy|hy⟩ <;> simp [a,b,hx,hy]

lemma gram_zero {p : Point} (hx : p 0 = 0) (hy : p 1 = 0) :
    gram a b p = ![1,0,40401/40000] := by
  rw [gram,da.grad,db.grad,dot₃,dot₃,dot₃]
  funext i
  fin_cases i <;> norm_num [a,hx,hy,ε]

lemma gram_two_pi {p : Point} (hx : p 0 = 0) (hy : p 1 = 2*π) :
    gram a b p = ![1,0,39601/40000] := by
  rw [gram,da.grad,db.grad,dot₃,dot₃,dot₃]
  funext i
  fin_cases i <;> norm_num [a,hx,hy,ε]

theorem rank_gap : arcRank a b D p₀ = 1 ∧ globalRank a b D p₀ = 2 := by
  have hz := (first_fibre p₀_mem).mpr ⟨rfl,Or.inl rfl⟩
  have ht := (first_fibre p₁_mem).mpr ⟨rfl,Or.inr rfl⟩
  have h₀ : p₀ ∈ fibre a b D p₀ := self_mem_fibre p₀_mem a b
  have h₁ : p₁ ∈ fibre a b D p₀ := ⟨p₁_mem,ht.1.trans hz.1.symm,ht.2.trans hz.2.symm⟩
  have hG₀ := gram_zero (p := p₀) rfl rfl
  have hG₁ := gram_two_pi (p := p₁) rfl rfl
  refine ⟨local_one _,le_antisymm ?_ (two_le_rankOn h₀ h₁ ?_)⟩
  · apply rankOn_le_two h₀ (v := ![0,0,1])
    · intro he
      have := congrFun he 2
      simp at this
    · rintro p ⟨hp,ha,hb⟩
      obtain ⟨hx,hy|hy⟩ := (first_fibre hp).mp ⟨ha.trans hz.1,hb.trans hz.2⟩
      · refine ⟨0,?_⟩
        rw [gram_zero hx hy,hG₀,sub_self,zero_smul]
      · refine ⟨-(1/50:ℝ),?_⟩
        rw [gram_two_pi hx hy,hG₀]
        funext i
        fin_cases i <;> norm_num
  · intro he
    rw [hG₁,hG₀] at he
    have := congrFun he 2
    norm_num at this

/-- The second fibre has a rigid half-angle. The two estimates rule out both
signs without requiring a monotonicity theorem for a fractional power. -/
lemma rigid_angle {v t h z : ℝ} (hv : 0 < v) (ht : v^2 ≤ t) (htu : t ≤ 1)
    (hh : 0 < h) (hc : h^2 + z^2 = 1) (hd : v = 1 - 2*z^2)
    (he : 2*h*z + ε*t*h = ε*v^2) : z = 0 := by
  have h₀ : 1/2 < h := by nlinarith
  have h₁ : h ≤ 1 := by nlinarith [sq_nonneg z]
  have hz : -1 ≤ z ∧ z ≤ 1 := by constructor <;> nlinarith [sq_nonneg h]
  unfold ε at he
  rcases lt_trichotomy z 0 with hn|heq|hp
  · have hh' : t*h ≤ 1 := by nlinarith
    have hu : 1 - v^2 ≤ 4*z^2 := by nlinarith [sq_nonneg (1-v)]
    have hl : z^2 ≤ -z := by nlinarith [hz.1]
    nlinarith
  · exact heq
  · have h₁' : v^2 - t*h ≤ 1-h := by nlinarith
    have hu : 1-h ≤ z^2 := by nlinarith
    have hl : z^2 ≤ z := by nlinarith [hz.2]
    nlinarith

lemma angle_between {p : Point} (hp : p ∈ D) (h : cos (p 1) < 0) :
    0 < p 1 ∧ p 1 < 2*π := by
  obtain ⟨_,_,h₀,h₁⟩ := coordinates hp
  constructor
  · by_contra! h'
    have := cos_pos_of_mem_Ioo (x := p 1) ⟨by linarith [pi_gt_three],by linarith [pi_pos]⟩
    linarith
  · by_contra! h'
    have hx := cos_pos_of_mem_Ioo (x := p 1 - 2*π) ⟨by linarith [pi_pos],by linarith [pi_gt_three]⟩
    rw [cos_sub_two_pi] at hx
    linarith

theorem second_fibre {p : Point} (hp : p ∈ D) :
    (a p = -1 ∧ b p = ε) ↔ p 0 = 0 ∧ p 1 = π := by
  constructor
  · rintro ⟨ha,hb⟩
    have hv : exp (-p 0) = -cos (p 1) := by
      rw [exp_neg]
      apply mul_left_cancel₀ (exp_ne_zero (p 0))
      rw [mul_inv_cancel₀ (exp_ne_zero _),mul_neg,← a,ha,neg_neg]
    have hx : 0 ≤ p 0 := by
      have h₀ : exp (-p 0) ≤ exp 0 := by rw [hv,exp_zero]; linarith [neg_one_le_cos (p 1)]
      linarith [exp_le_exp.mp h₀]
    have hneg : cos (p 1) < 0 := by linarith [exp_pos (-p 0)]
    obtain ⟨h₀,h₁⟩ := angle_between hp hneg
    have hs : 0 < sin (p 1/2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hu : exp ((k-2)*p 0) ≤ 1 :=
      exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith [k_bounds.2]) hx)
    have hl : exp (-p 0)^2 ≤ exp ((k-2)*p 0) := by
      rw [← Plane.exp₂,exp_le_exp]
      nlinarith [k_bounds.1]
    have he : 2 * sin (p 1/2) * cos (p 1/2) +
        ε * exp ((k-2)*p 0) * sin (p 1/2) = ε * exp (-p 0)^2 := by
      apply mul_left_cancel₀ (exp_ne_zero (2*p 0))
      rw [← Plane.exp₂,show 2 * -p 0 = -(2*p 0) by ring,exp_neg]
      rw [b,half_sin (p 1),factor] at hb
      rw [mul_left_comm (exp (2*p 0)) ε, mul_inv_cancel₀ (exp_ne_zero _),mul_one]
      linear_combination hb
    have hcos := rigid_angle (exp_pos (-p 0)) hl hu hs (sin_sq_add_cos_sq (p 1/2))
      (by linarith [half_cos (p 1)]) he
    have hy : p 1/2 = π/2 := strictAntiOn_cos.injOn
      ⟨by linarith,by linarith⟩ ⟨by linarith [pi_pos],by linarith [pi_pos]⟩
      (hcos.trans cos_pi_div_two.symm)
    have hy' : p 1 = π := by linarith
    rw [hy',cos_pi,neg_neg] at hv
    have hxx := exp_injective (hv.trans exp_zero.symm)
    exact ⟨by linarith,hy'⟩
  · rintro ⟨hx,hy⟩
    simp [a,b,hx,hy]

theorem second_rank : globalRank a b D p₂ = 1 := by
  have h := (second_fibre p₂_mem).mpr ⟨rfl,rfl⟩
  apply rankOn_one
  rintro x ⟨hx,hax,hbx⟩ y ⟨hy,hay,hby⟩
  obtain ⟨hx₀,hx₁⟩ := (second_fibre hx).mp ⟨hax.trans h.1,hbx.trans h.2⟩
  obtain ⟨hy₀,hy₁⟩ := (second_fibre hy).mp ⟨hay.trans h.1,hby.trans h.2⟩
  simp [gram,da.grad,db.grad,a,hx₀,hx₁,hy₀,hy₁]

end Separation
end Heat.Flows
