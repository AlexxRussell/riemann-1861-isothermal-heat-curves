module

public import Heat.Normal.Degree
public import Heat.Normal.Direction

@[expose] public section

/-! A real change of coordinates carrying any nonzero direction to the third axis. -/

noncomputable section
namespace Heat.Normal
open MvPolynomial Matrix

variable {K : Type} [CommRing K]

@[simp] lemma rotate_C (A : Mat K) (c : K) : rotate A (C c) = C c :=
  (rotate A).commutes _

lemma rotate_lin (A B : Mat K) (i : Ix) : rotate A (lin B i) = lin (B*A) i := by
  have e (j : Ix) : rotate A (X j) = lin A j := MvPolynomial.aeval_X _ _
  rw [lin,map_sum]
  simp only [map_mul,rotate_C,e,lin,Matrix.mul_apply,map_sum,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

lemma rotate_mul (A B : Mat K) (p : P K) : rotate A (rotate B p) = rotate (B*A) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg => rw [map_add,map_add,map_add,hf,hg]
  | mul_X p i hp =>
    rw [map_mul,map_mul,hp,map_mul]
    rw [show rotate B (X i) = lin B i from MvPolynomial.aeval_X _ _,rotate_lin]
    rw [show rotate (B*A) (X i) = lin (B*A) i from MvPolynomial.aeval_X _ _]

lemma Orth.mul {A B : Mat K} (hA : Orth A) (hB : Orth B) : Orth (A*B) := by
  unfold Orth at *
  rw [transpose_mul,mul_assoc,← mul_assoc B,hB,one_mul,hA]

lemma Orth.transpose {A : Mat K} (hA : Orth A) : Orth Aᵀ := by
  rw [Orth,transpose_transpose]
  exact mul_eq_one_comm.mp hA

lemma SixFamilies.rotate_by {v : Poly} (h : SixFamilies v) {A : Mat ℝ} (ha : Orth A) :
    SixFamilies (rotate A v) := by
  obtain ⟨B,c,w,hb,hw,rfl⟩ := h
  exact ⟨B*A,c,w,hb.mul ha,hw,by rw [map_mul,rotate_C,rotate_mul]⟩

lemma six_rotate_iff (v : Poly) {A : Mat ℝ} (ha : Orth A) :
    SixFamilies (rotate A v) ↔ SixFamilies v := by
  refine ⟨fun h => ?_,fun h => h.rotate_by ha⟩
  have e := h.rotate_by ha.transpose
  rwa [rotate_mul,show A*Aᵀ = 1 from ha,rotate_one] at e

lemma real_norm_pos {u : Ix → ℝ} (hu : u ≠ 0) : 0 < u ⬝ᵥ u := by
  exact lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (u i))
    (Ne.symm (mt dotProduct_self_eq_zero.mp hu))

def axisProjection (w : Ix → ℝ) : Mat ℝ := Matrix.of fun i j => w i * w j / (w ⬝ᵥ w)

lemma axisProjection_proj (w : Ix → ℝ) : Proj (axisProjection w) := by
  by_cases hw : w = 0
  · subst w
    have h : axisProjection 0 = 0 := by ext; simp [axisProjection]
    simp [h,Proj,Sym]
  have hn := (real_norm_pos hw).ne'
  refine ⟨fun i j => by simp only [axisProjection,of_apply,mul_comm (w i) (w j)],?_⟩
  ext i j
  simp only [Matrix.mul_apply,axisProjection,of_apply]
  calc
    _ = (w i * w j / (w ⬝ᵥ w)^2) * (w ⬝ᵥ w) := by
      conv_rhs => rhs; unfold dotProduct
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      field_simp
    _ = _ := by field_simp

def reflector (w : Ix → ℝ) : Mat ℝ := 1 - axisProjection w - axisProjection w

lemma reflector_orth (w : Ix → ℝ) : Orth (reflector w) := by
  have h := axisProjection_proj w
  have e : (axisProjection w)ᵀ = axisProjection w := by ext i j; exact h.1 j i
  rw [Orth,reflector,transpose_sub,transpose_sub,e,transpose_one]
  simp only [sub_mul,mul_sub,one_mul,mul_one,h.2]
  abel

/-- The third column of an orthogonal matrix points in the given direction. -/
theorem axis_matrix (u : Ix → ℝ) (hu : u ≠ 0) :
    ∃ (A : Mat ℝ) (r : ℝ), Orth A ∧ 0 < r ∧ ∀ i, u i = r * A i 2 := by
  let r := Real.sqrt (u ⬝ᵥ u)
  have hr : 0 < r := Real.sqrt_pos_of_pos (real_norm_pos hu)
  have he : r^2 = u ⬝ᵥ u := Real.sq_sqrt (real_norm_pos hu).le
  let w : Ix → ℝ := fun i => u i - r * (1 : Mat ℝ) i 2
  by_cases h : w = 0
  · exact ⟨1,r,by simp [Orth],hr,fun i => sub_eq_zero.mp (congrFun h i)⟩
  have hw := (real_norm_pos h).ne'
  have he' : w ⬝ᵥ w = -2 * r * w 2 := by
    simp [w,dotProduct,Fin.sum_univ_three,Matrix.one_apply] at he ⊢
    linear_combination -he
  refine ⟨reflector w,r,reflector_orth w,hr,fun i => ?_⟩
  change u i = r * ((1 : Mat ℝ) i 2 - w i * w 2 / (w ⬝ᵥ w) - w i * w 2 / (w ⬝ᵥ w))
  field_simp
  rw [he']
  simp only [w]
  ring

theorem fixed_binary {v : Poly} (hv : v.IsHomogeneous 6) {u : Ix → ℝ}
    (hu : u ≠ 0) (h : Fixed u v) : SixFamilies v := by
  obtain ⟨A,r,ha,hr,he⟩ := axis_matrix u hu
  apply (six_rotate_iff _ ha).mp
  apply First.direct
  refine Or.inr (Or.inl ⟨hv.aeval (lin A) (homogeneous_lin A),?_⟩)
  apply mul_left_cancel₀ (show (C r : Poly) ≠ 0 from
    (map_ne_zero_iff _ (C_injective Ix ℝ)).mpr hr.ne')
  rw [mul_zero,d_rotate,Finset.mul_sum]
  have e := congrArg (rotate A) h
  unfold directional at e
  rw [map_sum,map_zero] at e
  refine Eq.trans ?_ e
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,rotate_C,he,map_mul,mul_assoc]

end Heat.Normal
