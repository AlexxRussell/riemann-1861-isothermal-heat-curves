module

public import Heat.Mixed.Equations

@[expose] public section

/-! Cubes of quadrics and quadrics with at most two distinct nonzero eigenvalues. -/

noncomputable section
namespace Heat.Normal
open MvPolynomial

lemma D0 (a b c : ℝ) : eval (axis 0) (D a b c) = a := by simp [D,axis,x,y,z]
lemma D1 (a b c : ℝ) : eval (axis 1) (D a b c) = b := by simp [D,axis,x,y,z]
lemma D2 (a b c : ℝ) : eval (axis 2) (D a b c) = c := by simp [D,axis,x,y,z]

lemma fixed_z {v : Poly} (hv : v.IsHomogeneous 6) (h : Fixed (axis 2) v) : SixFamilies v :=
  First.direct (Or.inr (Or.inl ⟨hv,by simpa [Fixed,directional,axis,Pi.single_apply] using h⟩))

lemma D_fixed (a b : ℝ) : Fixed (axis 2) (D a b 0) := by
  simp [Fixed,directional,axis,Pi.single_apply,D,x,y,z]

lemma axial_generated (a b : ℝ) : Generated ρ (z^2) 1 (axialQ a b) :=
  ((Generated.first _ _).scale a).add ((Generated.second _ _).scale b)

lemma axial_first {v : Poly} (h : Generated ρ (z^2) 3 v) : First v := by
  obtain ⟨a,b,c,d,e⟩ := h.cubic
  exact Or.inr (Or.inr (Or.inr ⟨a,b,c,d,by rw [e]; ring⟩))

lemma quadratic_roots {a b c P Q S : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (ea : a = P*a + Q*a^2 + S*a^3)
    (eb : b = P*b + Q*b^2 + S*b^3)
    (ec : c = P*c + Q*c^2 + S*c^3) : S = 0 := by
  have h (x : ℝ) (hx : x ≠ 0) (e : x = P*x + Q*x^2 + S*x^3) :
      1 = P + Q*x + S*x^2 := by
    apply mul_left_cancel₀ hx
    linear_combination e
  have h₁ := h a ha ea
  have h₂ := h b hb eb
  have h₃ := h c hc ec
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hab)
    (sub_ne_zero.mpr hbc)) (sub_ne_zero.mpr hac))
  rw [zero_mul]
  linear_combination (c-b)*h₁ + (a-c)*h₂ + (b-a)*h₃

lemma no_three_nonzero {a b c P Q S : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (hs : S ≠ 0)
    (h : D a b c = C P*D a b c + C Q*D (a^2) (b^2) (c^2) +
      C S*D (a^3) (b^3) (c^3)) : c = 0 := by
  by_contra hc
  apply hs
  apply quadratic_roots (P := P) (Q := Q) ha hb hc hab hbc hac
  · simpa only [map_mul,map_add,eval_C,D0] using congrArg (eval (axis 0)) h
  · simpa only [map_mul,map_add,eval_C,D1] using congrArg (eval (axis 1)) h
  · simpa only [map_mul,map_add,eval_C,D2] using congrArg (eval (axis 2)) h

lemma G_diag (a b c d e f : ℝ) :
    G (D a b c) (D d e f) = 4*D (a*d) (b*e) (c*f) := by
  norm_num [D,x,y,z,G,pderiv_pow,pderiv_mul]
  ring

lemma L2_cube (a b c : ℝ) :
    L (L (D a b c ^ 3)) =
    C (24*(a+b+c)^2+48*(a^2+b^2+c^2))*D a b c +
    C (96*(a+b+c))*D (a^2) (b^2) (c^2) + C 192 * D (a^3) (b^3) (c^3) := by
  have h : L (D a b c ^ 3) = C (6*(a+b+c))*D a b c^2 +
      C 24*(D a b c * D (a^2) (b^2) (c^2)) := by
    rw [L_cube,L_D,G_D]
    simp only [map_mul,map_ofNat]
    ring
  rw [h,L_add,L_scale,L_scale,L_sq,L_mul,L_D,L_D,G_D,G_diag]
  simp only [map_mul,map_add,map_pow,map_ofNat,← pow_succ']
  ring

lemma pure_cube {a b c β : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hq : L (L (C β * D a b c^3)) = D a b c) :
    SixFamilies (C β * D a b c^3) := by
  have hβ : β ≠ 0 := by
    intro h
    rw [h,map_zero,zero_mul,L_zero,L_zero] at hq
    exact ha (by rw [← D0 a b c,← hq,map_zero])
  rw [L_scale,L_scale,L2_cube,mul_add,mul_add,← mul_assoc,← mul_assoc,← mul_assoc,
    ← map_mul,← map_mul,← map_mul] at hq
  have hc := no_three_nonzero ha hb hab hbc hac (mul_ne_zero hβ (by norm_num : (192:ℝ) ≠ 0)) hq.symm
  subst c
  exact fixed_z (((degree_D a b 0).pow 3).C_mul β) (((D_fixed a b).pow _).scale β)

end Heat.Normal
