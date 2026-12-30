module

public import Heat.Normal.Axes
public import Heat.Normal.Residual

@[expose] public section

/-! Excluding the cubic exception without integration. -/

noncomputable section
namespace Heat.Normal
open MvPolynomial Matrix

lemma G_cube (f g : Poly) : G (f^3) g = 3*f^2*G f g := by
  rw [pow_succ,G_mul,G_sq]
  ring

lemma cubic_vanish {a : Point} {l : Poly} (h : eval a l = 0) (f : Poly) :
    eval a (L (f*l^3)) = 0 := by
  rw [L_mul,L_cube,G_comm,G_cube]
  simp [h]

lemma sextic_trace {F l : Poly} {b c d : ℝ} (hb : b ≠ 0)
    (hv : L (C b * F^2 + C c * (F*l^3) + C d * l^6) = l*F)
    (x : Point) (hx : eval x l = 0) :
    eval x F * eval x (L F) + eval x (G F F) = 0 := by
  rw [L_add,L_add,L_scale,L_scale,L_scale,L_sq,
    show l^6 = l^3*l^3 from (pow_add l 3 3)] at hv
  have e := congrArg (eval x) hv
  simp only [map_add,map_mul,map_ofNat,eval_C,cubic_vanish hx,hx,mul_zero,zero_mul,
    add_zero] at e
  have e' := (mul_eq_zero.mp e).resolve_left hb
  linarith only [e']

lemma quartic_trace {F : Poly} {a t : ℝ} (ht : t ≠ 0)
    (h : L (C t * z * F) = C a * (C t * z)^2)
    (x : Point) (hx : eval x z = 0) :
    eval x (pderiv 2 F) = 0 ∧
      3 * eval x (L F) =
      2 * (eval x (pderiv 0 (pderiv 0 F)) + eval x (pderiv 1 (pderiv 1 F))) := by
  rw [mul_assoc,L_scale,L_mul,L_z,zero_mul,zero_add,G_z] at h
  have e := congrArg (eval x) h
  have e' := congrArg (pderiv 2) h
  rw [pderiv_C_mul,map_add,pderiv_mul,pderiv_mul,pderiv_C_mul,pderiv_pow] at e'
  have h₂ := congrArg (eval x) e'
  have hz : pderiv 2 z = 1 := by simp [z]
  have hd : pderiv 2 (2:Poly) = 0 := (pderiv 2).map_natCast 2
  simp only [map_add,map_mul,map_pow,eval_C,map_ofNat,hx,hz,hd,Nat.reduceSub,
    zero_pow (by decide : 2 ≠ 0),pow_one,mul_zero,zero_mul,one_mul,add_zero,zero_add] at e h₂
  constructor
  · have e₁ := (mul_eq_zero.mp e).resolve_left ht
    linarith only [e₁]
  · have e₂ := (mul_eq_zero.mp h₂).resolve_left ht
    simp only [L,map_add] at e₂ ⊢
    linarith only [e₂]

lemma plane_equation {F : Poly} {a b c d t : ℝ} (ht : t ≠ 0) (hb : b ≠ 0)
    (h : L (C t * z * F) = C a * (C t * z)^2)
    (hv : L (C b * F^2 + C c * (F*(C t*z)^3) + C d * (C t*z)^6) = C t*z*F)
    (x : Point) (hx : eval x z = 0) :
    3*((eval x (pderiv 0 F))^2 + (eval x (pderiv 1 F))^2) +
      2 * eval x F * (eval x (pderiv 0 (pderiv 0 F)) + eval x (pderiv 1 (pderiv 1 F))) = 0 := by
  obtain ⟨e,h₀⟩ := quartic_trace ht h x hx
  have h₁ := sextic_trace hb hv x (by rw [map_mul,hx,mul_zero])
  simp only [G,map_add,map_mul,e] at h₁
  linear_combination 3*h₁ - eval x F*h₀

lemma axis_contradiction {F : Poly} {a b c d t : ℝ} (ht : t ≠ 0) (hb : b ≠ 0)
    (hF : F.IsHomogeneous 3)
    (h : L (C t * z * F) = C a * (C t * z)^2)
    (hv : L (C b * F^2 + C c * (F*(C t*z)^3) + C d * (C t*z)^6) = C t*z*F) :
    z ∣ F := by
  have h₀ := plane_equation ht hb h hv (axis 0) (by simp [axis,z])
  have h₁ := plane_equation ht hb h hv (axis 1) (by simp [axis,z])
  rw [cubic_second_axis hF,cubic_second_axis hF,euler_axis hF 0] at h₀
  rw [cubic_second_axis hF,cubic_second_axis hF,euler_axis hF 1] at h₁
  norm_num at h₀ h₁
  obtain ⟨hu,hw,hr,hs⟩ := Heat.cubic_excluded (eval (axis 0) F) (eval (axis 0) (pderiv 1 F))
    (eval (axis 1) (pderiv 0 F)) (eval (axis 1) F)
    (by unfold cubicAxis; linear_combination h₀) (by unfold cubicAxis; linear_combination h₁)
  exact cubic_dvd hF hu hw hr hs

theorem cubic_impossible (v : Poly) : ¬ CubicCase v (L v) (L (L v)) := by
  rintro ⟨l,F,a,b,c,d,hl,hF,hnl,hdiv,_,hb,hq,hp,hv⟩
  obtain ⟨A,t,ha,ht,he⟩ := linear_to_axis hl hnl
  have h₁ := congrArg (rotate A) hq
  have h₂ := congrArg (rotate A) hp
  have h₃ := congrArg (rotate A) hv
  rw [← L_rotate A ha,h₂] at h₁
  rw [← L_rotate A ha,h₃] at h₂
  simp only [map_add,map_mul,map_pow,rotate_C,he] at h₁ h₂
  have hd := axis_contradiction ht.ne' hb (hF.aeval (lin A) (homogeneous_lin A)) h₁ h₂
  have hu : IsUnit (C t : Poly) := (isUnit_iff_ne_zero.mpr ht.ne').map _
  have hd' : rotate A l ∣ rotate A F := by rw [he,hu.mul_left_dvd]; exact hd
  have h := map_dvd (rotate Aᵀ) hd'
  rw [rotate_mul,rotate_mul,show A*Aᵀ = 1 from ha,rotate_one,rotate_one] at h
  exact hdiv h

theorem principal_alternatives {v : Poly} (hv : v.IsHomogeneous 6) (had : Admissible v) :
    SixFamilies v ∨ R4 v (L v) (L (L v)) ∨ R5 v (L v) (L (L v)) :=
  (rational_alternatives hv had).imp_right fun h =>
    h.imp_right fun h' => h'.resolve_right (cubic_impossible v)

end Heat.Normal
