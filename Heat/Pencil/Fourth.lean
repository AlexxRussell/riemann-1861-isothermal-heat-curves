module

public import Heat.Pencil.NormalVector

@[expose] public section

/-! The two null generators of the diagonal pencil give Family 4. -/

noncomputable section
namespace Heat.Normal
open MvPolynomial Matrix

variable {u w : Ix → ℂ} {ν : Ix → ℝ} {a b c d l m : ℂ} {v : Poly}

lemma diagonal_null (hu : ∑ i, (ν i : ℂ)*u i = 0) (hw : ∑ i, (ν i : ℂ)*w i = 0)
    (he : diagonal u * diagonal u = a • diagonal u + b • diagonal w) :
    ∑ i, (ν i : ℂ)*(u i)^2 = 0 := by
  have e (i : Ix) : (u i)^2 = a*u i + b*w i := by
    have h := congrArg (fun M : Mat ℂ => M i i) he
    simpa [diagonal_mul_diagonal,pow_two] using h
  calc
    _ = a*(∑ i, (ν i : ℂ)*u i) + b*(∑ i, (ν i : ℂ)*w i) := by
      rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [e]
      ring
    _ = 0 := by rw [hu,hw,mul_zero,mul_zero,zero_add]

lemma null_independent
    (en : diagonal w * diagonal w = c • diagonal u + d • diagonal w)
    (h : ¬Within (diagonal u) (diagonal w) (jordan (diagonal u) (diagonal w))) :
    w ≠ 0 ∧ ∀ t : ℂ, u ≠ t • w := by
  constructor
  · intro e
    apply h
    exact ⟨0,0,by simp [jordan,e]⟩
  intro t e
  apply h
  have h' : diagonal u = t • diagonal w := by
    rw [e]
    ext i j
    by_cases h : i = j
    · subst j; simp
    · simp [diagonal_apply_ne _ h]
  have hj : jordan (diagonal u) (diagonal w) =
      (2*t) • (diagonal w * diagonal w) := by
    rw [h',jordan,Matrix.smul_mul,Matrix.mul_smul,mul_smul,two_smul]
  rw [hj]
  exact (show Within (diagonal u) (diagonal w) (diagonal w*diagonal w)
    from ⟨c,d,en⟩).smul _

lemma realPart_cx (v : Poly) : realPart v (cx v) := by
  change cx v = C (1/2:ℂ)*(cx v + conjP (cx v))
  rw [conj_cx,← two_mul,← map_ofNat (C : ℂ →+* P ℂ) 2,← mul_assoc,← map_mul]
  norm_num

theorem fourth_diagonal (hr : RealPair u w)
    (em : diagonal u * diagonal u = a • diagonal u + b • diagonal w)
    (en : diagonal w * diagonal w = c • diagonal u + d • diagonal w)
    (h : ¬Within (diagonal u) (diagonal w) (jordan (diagonal u) (diagonal w)))
    (hc : c ≠ 0) (he : l*b+m*c = 0)
    (hv : cx v = C l*Q (diagonal u)^3 + C m*Q (diagonal w)^3) : Fourth v := by
  obtain ⟨hw,hi⟩ := null_independent en h
  obtain ⟨ν,hn,h₁,h₂⟩ := hr.normal
  let D : NullPlane :=
    ⟨ν,u,w,hn,h₁,h₂,diagonal_null h₁ h₂ em,diagonal_null h₂ h₁ (en.trans (add_comm ..)),
      pairing hw hi hn h₁ h₂ h,hr,a,b,c,d,em,en⟩
  have h₃ : (C (l/c)*C c : P ℂ) = C l := by rw [← map_mul,div_mul_cancel₀ _ hc]
  have h₄ : (C (l/c)*C b : P ℂ) = -C m := by
    rw [← map_mul,← map_neg]
    congr 1
    apply mul_right_cancel₀ hc
    rw [mul_right_comm,div_mul_cancel₀ _ hc,neg_mul]
    exact eq_neg_of_add_eq_zero_left he
  have e : D.form (l/c) = cx v := by
    change C (l/c) * (C c*Q (diagonal u)^3 - C b*Q (diagonal w)^3) = _
    rw [hv,mul_sub,← mul_assoc,← mul_assoc,h₃,h₄,neg_mul,sub_neg_eq_add]
  exact ⟨D,l/c,by rw [e]; exact realPart_cx v⟩

theorem fourth_transport {A : Mat ℝ} {M N : Mat ℂ} (ha : Orth A)
    (h₁ : transform (cm A) M = diagonal u) (h₂ : transform (cm A) N = diagonal w)
    (hr : RealPair u w)
    (em : M*M = a • M + b • N) (en : N*N = c • M + d • N)
    (h : ¬Within M N (jordan M N))
    (hc : c ≠ 0) (he : l*b+m*c = 0)
    (hv : cx v = C l*Q M^3 + C m*Q N^3) : SixFamilies v := by
  have e := transform_solution (cm_orth ha) em
  have f' : transform (cm A) N * transform (cm A) N =
      c • transform (cm A) M + d • transform (cm A) N := by
    rw [← transform_mul (cm_orth ha),en,transform_add,transform_scale,transform_scale]
  have g : ¬Within (transform (cm A) M) (transform (cm A) N)
      (jordan (transform (cm A) M) (transform (cm A) N)) := by
    rw [← transform_jordan (cm_orth ha),transform_within (cm_orth ha)]
    exact h
  have e' := cm_cubes hv A
  rw [h₁,h₂] at e f' g e'
  exact (six_rotate_iff _ ha).mp (fourth_diagonal hr e f' g hc he e').direct

end Heat.Normal
