module

public import Heat.Mixed.Rows

@[expose] public section

/-! The radial coefficients when the first two eigenvalues coincide. -/

noncomputable section
namespace Heat.Normal

structure AxialRows (a c s u d X Y Z : ℝ) : Prop where
  xx : 4*(s-4*a)*X = d*a^2
  xz : 2*(s-2*a-2*c)*Y = d*a*c
  zz : 4*(s-4*c)*Z = d*c^2
  plane : 16*X+2*Y = (d-12*u*(s-2*a))*a
  axis : 12*Z+4*Y = (d-12*u*(s-2*c))*c
  rel : d = 1+12*u*(a+a+c+s)

variable {a c s u d A B E P Q R' X Y Z : ℝ}

lemma OddRow.equal (r : OddRow a a c s X Y Z) (h : a ≠ c) :
    Y = -X ∧ Z = 0 ∧ (s ≠ 4*a → X = 0) := by
  have hz : Z = 0 := by
    by_contra hz
    have h' := (mul_eq_zero.mp r.mixed).resolve_right hz
    have hx := (mul_eq_zero.mp r.left).resolve_left (by intro e; apply h; linarith)
    have hy := (mul_eq_zero.mp r.right).resolve_left (by intro e; apply h; linarith)
    apply hz
    linarith [r.trace]
  exact ⟨by linarith [r.trace],hz,fun e => (mul_eq_zero.mp r.left).resolve_left
    (by intro h'; apply e; linarith)⟩

lemma OddRow.unequal (r : OddRow a c a s X Y Z) (h : a ≠ c) :
    Y = 0 ∧ Z = -3*X ∧ (s ≠ 3*a+c → X = 0) := by
  have hy : Y = 0 := by
    by_contra hy
    have h' := (mul_eq_zero.mp r.right).resolve_right hy
    have hx := (mul_eq_zero.mp r.left).resolve_left (by intro e; apply h; linarith)
    have hz := (mul_eq_zero.mp r.mixed).resolve_left (by intro e; apply h; linarith)
    apply hy
    linarith [r.trace]
  exact ⟨hy,by linarith [r.trace],fun e => (mul_eq_zero.mp r.left).resolve_left
    (by intro h'; apply e; linarith)⟩

lemma Rows.equal (r : Rows a a c s u d A B E P Q R') (h : a ≠ c)
    (hrel : d = 1+12*u*(a+a+c+s)) :
    B = A ∧ R' = Q ∧ (s ≠ 4*a → (2*A-P)/8 = 0) ∧
    AxialRows a c s u d ((6*A+P)/8) Q E := by
  have h₁ : (s-4*a)*(A-B) = 0 := by linear_combination (r.x.pure-r.y.pure)/4
  have h₂ : (s-2*a-2*c)*(Q-R') = 0 := by linear_combination (r.x.right-r.y.left)/2
  have h₃ : 6*(A-B) + (Q-R') = 0 := by linear_combination (r.x.trace-r.y.trace)/2
  have hA : B = A := by
    by_contra hA
    have e₁ := (mul_eq_zero.mp h₁).resolve_right (sub_ne_zero.mpr (Ne.symm hA))
    have e₂ := (mul_eq_zero.mp h₂).resolve_left (by intro e₂; apply h; linarith)
    apply hA; linarith
  have hR : R' = Q := by linarith
  have hP : (s-4*a)*((2*A-P)/8) = 0 := by linear_combination (r.x.pure-r.x.left)/16
  refine ⟨hA,hR,fun e => (mul_eq_zero.mp hP).resolve_left (sub_ne_zero.mpr e),
    ⟨?_,r.x.right,r.z.pure,?_,?_,hrel⟩⟩
  · linear_combination 3*r.x.pure/4 + r.x.left/4
  · linear_combination r.x.trace
  · linear_combination r.z.trace - 2*hR

lemma AxialRows.zero_plane (r : AxialRows 0 c s u d X Y Z) (hc : c ≠ 0) :
    X = 0 ∧ Y = 0 := by
  have hx : s*X = 0 := by linear_combination r.xx/4
  have hy : (s-2*c)*Y = 0 := by linear_combination r.xz/2
  have ht : 16*X+2*Y = 0 := by linear_combination r.plane
  rcases mul_eq_zero.mp hx with h | h
  · have e := (mul_eq_zero.mp hy).resolve_left (by intro e; apply hc; linarith)
    exact ⟨by linarith,e⟩
  exact ⟨h,by linarith⟩

lemma AxialRows.zero_axis (r : AxialRows a 0 s u d X Y Z) (ha : a ≠ 0) :
    Y = 0 ∧ Z = 0 := by
  have hz : s*Z = 0 := by linear_combination r.zz/4
  have hy : (s-2*a)*Y = 0 := by linear_combination r.xz/2
  have ht : 12*Z+4*Y = 0 := by linear_combination r.axis
  rcases mul_eq_zero.mp hz with h | h
  · have e := (mul_eq_zero.mp hy).resolve_left (by intro e; apply ha; linarith)
    exact ⟨e,by linarith⟩
  exact ⟨by linarith,h⟩

lemma AxialRows.four (r : AxialRows a c (4*a) u d X Y Z)
    (ha : a ≠ 0) (hc : c ≠ 0) (h : a ≠ c) :
    c = 2*a ∧ 2*X = -3*u*a^2 ∧ Y = 0 ∧ Z = 0 := by
  have hd : d = 0 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 ha)
    linear_combination -r.xx
  have hu : u ≠ 0 := by intro e; have h' := r.rel; norm_num [hd,e] at h'
  subst d
  have hy := (mul_eq_zero.mp (r.xz.trans (by ring))).resolve_left
    (mul_ne_zero two_ne_zero (by intro e; apply h; linarith))
  have hz := (mul_eq_zero.mp (r.zz.trans (zero_mul _))).resolve_left
    (mul_ne_zero (by norm_num) (by intro e; apply h; linarith))
  refine ⟨?_,?_,hy,hz⟩
  · apply mul_right_cancel₀ (mul_ne_zero hu hc)
    linear_combination -r.axis/24 + hz/2 + hy/6
  · linear_combination r.plane/8 - hy/4

lemma AxialRows.not_three (r : AxialRows a c (3*a+c) u d X Y Z)
    (ha : a ≠ 0) (hc : c ≠ 0) (h : a ≠ c) : False := by
  have h₁ : d*(2*c-5*a) + 12*u*(a+c)*(a-c) = 0 := by
    apply mul_right_cancel₀ ha
    rw [zero_mul]
    linear_combination (a-c)*r.plane + 4*r.xx - r.xz
  have h₂ : d*(2*c+a) + 12*u*(3*a-c)*(a-c) = 0 := by
    apply mul_right_cancel₀ hc
    rw [zero_mul]
    linear_combination (a-c)*r.axis - r.zz - 2*r.xz
  have hd : d = 0 := by
    have hp : 0 < 4*a^2-2*a*c+c^2 := by nlinarith [sq_pos_of_ne_zero ha,sq_nonneg (a-c)]
    apply mul_right_cancel₀ hp.ne'
    rw [zero_mul]
    linear_combination ((a+c)*h₂ - (3*a-c)*h₁)/4
  have hu : u ≠ 0 := by intro e; have h' := r.rel; norm_num [hd,e] at h'
  apply mul_ne_zero (mul_ne_zero hu ha) (sub_ne_zero.mpr h)
  rw [hd] at h₁ h₂
  linear_combination (h₁+h₂)/48

end Heat.Normal
