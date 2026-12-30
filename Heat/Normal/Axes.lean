module

public import Heat.Normal.Householder
public import Heat.Obstructions

@[expose] public section

/-! A binary cubic is detected by its values and transverse derivatives on
the two coordinate axes. The proof only uses Euler's identity. -/

noncomputable section
namespace Heat.Normal
open MvPolynomial Matrix

def axis (i : Ix) : Point := Pi.single i 1

lemma euler_axis {p : Poly} {n : ℕ} (h : p.IsHomogeneous n) (i : Ix) :
    eval (axis i) (pderiv i p) = n * eval (axis i) p := by
  have e := congrArg (eval (axis i)) h.sum_X_mul_pderiv
  simpa [axis,Pi.single_apply,nsmul_eq_mul] using e

lemma linear_axis {p : Poly} (h : p.IsHomogeneous 1) (i : Ix) :
    pderiv i p = C (eval (axis i) p) := by
  have he : (pderiv i p).IsHomogeneous 0 := h.pderiv
  rw [← totalDegree_zero_iff_isHomogeneous,totalDegree_eq_zero_iff_eq_C] at he
  have hi := euler_axis h i
  rw [he,eval_C,Nat.cast_one,one_mul] at hi
  exact he.trans (congrArg C hi)

lemma linear_sum {p : Poly} (h : p.IsHomogeneous 1) :
    p = ∑ i, C (eval (axis i) p)*X i := by
  have he := h.sum_X_mul_pderiv
  rw [one_smul] at he
  refine he.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [linear_axis h,mul_comm]

lemma linear_to_axis {l : Poly} (hl : l.IsHomogeneous 1) (hn : l ≠ 0) :
    ∃ (A : Mat ℝ) (t : ℝ), Orth A ∧ 0 < t ∧ rotate A l = C t * z := by
  let u : Ix → ℝ := fun i => eval (axis i) l
  have hu : u ≠ 0 := by
    intro h
    apply hn
    rw [linear_sum hl]
    exact Finset.sum_eq_zero fun i _ => by rw [show eval (axis i) l = 0 from congrFun h i,
      map_zero,zero_mul]
  obtain ⟨A,t,hA,ht,he⟩ := axis_matrix u hu
  refine ⟨A,t,hA,ht,?_⟩
  have e : l = C t * lin Aᵀ 2 := by
    rw [linear_sum hl,lin,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [show eval (axis i) l = t * A i 2 from he i,transpose_apply,map_mul,mul_assoc]
  rw [e,map_mul,rotate_C,rotate_lin,show Aᵀ*A = 1 from mul_eq_one_comm.mp hA]
  simp [lin,Matrix.one_apply,z]

lemma euler_dvd {f : Poly} {n : ℕ} (hf : f.IsHomogeneous n) (hn : 0 < n)
    (h₀ : z ∣ pderiv 0 f) (h₁ : z ∣ pderiv 1 f) : z ∣ f := by
  have hu : IsUnit (n : Poly) := by
    rw [← map_natCast (C : ℝ →+* Poly)]
    exact (isUnit_iff_ne_zero.mpr (by exact_mod_cast hn.ne' : (n:ℝ) ≠ 0)).map _
  have e := hf.sum_X_mul_pderiv
  rw [nsmul_eq_mul,Fin.sum_univ_three] at e
  apply hu.dvd_mul_left.mp
  rw [← e]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_right h₀ _) (dvd_mul_of_dvd_right h₁ _))
    (dvd_mul_right _ _)

lemma linear_dvd {f : Poly} (hf : f.IsHomogeneous 1)
    (h₀ : eval (axis 0) f = 0) (h₁ : eval (axis 1) f = 0) : z ∣ f := by
  rw [linear_sum hf,Fin.sum_univ_three,h₀,h₁,map_zero,zero_mul,zero_mul,zero_add,zero_add]
  exact dvd_mul_left _ _

lemma cubic_second_axis {f : Poly} (hf : f.IsHomogeneous 3) (i j : Ix) :
    eval (axis i) (pderiv j (pderiv j f)) = 2 * eval (axis j) (pderiv i f) := by
  have e : (pderiv j (pderiv j f)).IsHomogeneous 1 := hf.pderiv.pderiv
  have hi : (pderiv i f).IsHomogeneous 2 := hf.pderiv
  have h1 := linear_axis e i
  have h2 := euler_axis hi j
  rw [mixed i j,mixed i j] at h1
  rw [linear_axis (show (pderiv j (pderiv i f)).IsHomogeneous 1 from hi.pderiv) j] at h1
  rw [← (C_injective Ix ℝ) h1]
  simpa using h2

lemma cubic_first_axis {f : Poly} (hf : f.IsHomogeneous 3) (i j : Ix) :
    eval (axis i) (pderiv i (pderiv j f)) = 2 * eval (axis i) (pderiv j f) := by
  simpa using euler_axis (n := 2) (p := pderiv j f) hf.pderiv i

lemma cubic_dvd {f : Poly} (hf : f.IsHomogeneous 3)
    (hu : eval (axis 0) f = 0) (hw : eval (axis 0) (pderiv 1 f) = 0)
    (hr : eval (axis 1) (pderiv 0 f) = 0) (hs : eval (axis 1) f = 0) : z ∣ f := by
  have hxx : z ∣ pderiv 0 (pderiv 0 f) := by
    apply linear_dvd hf.pderiv.pderiv
    · rw [cubic_first_axis hf,euler_axis hf,hu,mul_zero,mul_zero]
    · rw [cubic_second_axis hf,hw,mul_zero]
  have hxy : z ∣ pderiv 0 (pderiv 1 f) := by
    apply linear_dvd hf.pderiv.pderiv
    · rw [cubic_first_axis hf,hw,mul_zero]
    · rw [mixed 0 1,cubic_first_axis hf,hr,mul_zero]
  have hyy : z ∣ pderiv 1 (pderiv 1 f) := by
    apply linear_dvd hf.pderiv.pderiv
    · rw [cubic_second_axis hf,hr,mul_zero]
    · rw [cubic_first_axis hf,euler_axis hf,hs,mul_zero,mul_zero]
  exact euler_dvd hf (by decide)
    (euler_dvd (n := 2) hf.pderiv (by decide) hxx (by rwa [mixed]))
    (euler_dvd (n := 2) hf.pderiv (by decide) hxy hyy)

end Heat.Normal
