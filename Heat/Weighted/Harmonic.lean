module

public import Heat.Weighted.Cylinder

@[expose] public section

/-! The weight H and the second harmonic label Hs. The calculation is
pointwise on the upper half-space. -/

noncomputable section
namespace Heat.Weighted
open Flows Real Matrix Set Filter
open scoped Topology


variable {p : Point}

lemma T_identity (hp : p ∈ upper) :
    (fun x => T x ^ 2) =ᶠ[𝓝 p] fun x => r x + X x := by
  filter_upwards [upper_open.mem_nhds hp] with x hx
  exact T_sq hx

lemma T_gradient (hp : p ∈ upper) :
    (2*T p) • gradient T p = gradient r p + gradient X p := by
  rw [← grad_add ((smooth_r hp).differentiableAt (by decide))
    ((smooth_X p).differentiableAt (by decide)),← grad_congr (T_identity hp)]
  funext i
  exact (coord_square (smooth_T hp) i).symm

lemma rX (hp : p ∈ upper) : gradient X p ⬝ᵥ gradient r p = p 0 / r p := by
  rw [x_grad,grad_r hp,dot₃]
  simp

lemma norm_X (p : Point) : gradient X p ⬝ᵥ gradient X p = 1 := by
  rw [x_grad,dot₃]
  simp

lemma rT (hp : p ∈ upper) : gradient T p ⬝ᵥ gradient r p = T p / (2*r p) := by
  have he := congrArg (fun g => g ⬝ᵥ gradient r p) (T_gradient hp)
  rw [smul_dotProduct,smul_eq_mul,add_dotProduct,norm_r hp,rX hp] at he
  apply mul_left_cancel₀ (show 2*T p ≠ 0 from mul_ne_zero two_ne_zero (T_pos hp).ne')
  rw [he]
  have hr := (r_pos hp).ne'
  field_simp
  linarith [T_sq hp]

lemma norm_T (hp : p ∈ upper) : gradient T p ⬝ᵥ gradient T p = 1 / (2*r p) := by
  have he := congrArg (fun g : Point => g ⬝ᵥ g) (T_gradient hp)
  rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,add_dotProduct,
    dotProduct_add,dotProduct_add,norm_r hp,rX hp,norm_X,dotProduct_comm _ (gradient X p),
    rX hp] at he
  have ht := mul_ne_zero (two_ne_zero : (2:ℝ) ≠ 0) (T_pos hp).ne'
  apply mul_left_cancel₀ ht
  apply mul_left_cancel₀ ht
  rw [he]
  have hr := (r_pos hp).ne'
  field_simp
  linarith [T_sq hp]

lemma lap_T (hp : p ∈ upper) : laplacian T p = 0 := by
  have h := lap_congr (T_identity hp)
  rw [lap_square (smooth_T hp),lap_add (smooth_r hp) (smooth_X p),lap_r hp,
    lap_X,norm_T hp] at h
  apply mul_left_cancel₀ (mul_ne_zero (two_ne_zero : (2:ℝ) ≠ 0) (T_pos hp).ne')
  have hr := (r_pos hp).ne'
  field_simp at h
  apply mul_left_cancel₀ hr
  linarith only [h]

lemma Hr_identity (hp : p ∈ upper) : (fun x => H x * r x) =ᶠ[𝓝 p] T := by
  filter_upwards [upper_open.mem_nhds hp] with x hx
  exact Hr hx

lemma Hr_gradient (hp : p ∈ upper) :
    r p • gradient H p + H p • gradient r p = gradient T p := by
  rw [← grad_mul ((smooth_H hp).differentiableAt (by decide))
    ((smooth_r hp).differentiableAt (by decide)),grad_congr (Hr_identity hp)]

lemma rH (hp : p ∈ upper) : gradient H p ⬝ᵥ gradient r p = -H p / (2*r p) := by
  have h := congrArg (fun g => g ⬝ᵥ gradient r p) (Hr_gradient hp)
  rw [add_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul,norm_r hp,
    rT hp,← Hr hp] at h
  have hr := (r_pos hp).ne'
  field_simp at h ⊢
  linarith only [h]

lemma norm_H (hp : p ∈ upper) : gradient H p ⬝ᵥ gradient H p = 1 / (2*r p^3) := by
  have h := congrArg (fun g : Point => g ⬝ᵥ g) (Hr_gradient hp)
  simp only [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul] at h
  rw [norm_r hp,norm_T hp,rH hp,dotProduct_comm (gradient r p) (gradient H p),rH hp] at h
  have hr := (r_pos hp).ne'
  field_simp at h ⊢
  linarith only [h]

theorem harmonic_H (hp : p ∈ upper) : laplacian H p = 0 := by
  have h := lap_congr (Hr_identity hp)
  rw [lap_mul (smooth_H hp) (smooth_r hp),lap_T hp,lap_r hp,rH hp] at h
  apply mul_right_cancel₀ (r_pos hp).ne'
  have hr := (r_pos hp).ne'
  field_simp at h
  apply mul_right_cancel₀ hr
  linarith only [h]

lemma vertical_H (hp : p ∈ upper) : gradient H p 2 = 0 := by
  have h := congrFun (Hr_gradient hp) 2
  have e := congrFun (T_gradient hp) 2
  rw [grad_r hp,x_grad] at e
  rw [grad_r hp] at h
  simp only [Pi.smul_apply,smul_eq_mul,Pi.add_apply,Matrix.cons_val,mul_zero,add_zero] at h e
  rw [← h] at e
  exact (mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_left
    (mul_ne_zero two_ne_zero (T_pos hp).ne'))).resolve_left (r_pos hp).ne'

lemma h_s (hp : p ∈ upper) : gradient H p ⬝ᵥ gradient s p = -H p / (2*r p) := by
  rw [grad_s hp,dotProduct_add,rH hp,z_grad,dot₃,vertical_H hp]
  simp only [Matrix.cons_val,mul_zero,zero_mul,add_zero]

lemma grad_Q (hp : p ∈ upper) :
    gradient Q p = s p • gradient H p + H p • gradient s p :=
  grad_mul ((smooth_H hp).differentiableAt (by decide))
    ((smooth_s hp).differentiableAt (by decide))

theorem harmonic_Q (hp : p ∈ upper) : laplacian Q p = 0 := by
  unfold Q
  rw [lap_mul (smooth_H hp) (smooth_s hp),harmonic_H hp,h_s hp,lap_s hp]
  have hr := (r_pos hp).ne'
  field_simp
  ring

end Heat.Weighted
