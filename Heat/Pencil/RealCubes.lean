module

public import Heat.Pencil.Fourth
public import Heat.Pencil.Jordan

@[expose] public section

/-! Real pairs of cubes. A nonzero off-diagonal coefficient in the square
relation makes the second generator a polynomial in the first. -/

noncomputable section
namespace Heat.Normal
open MvPolynomial Matrix

variable {M N A : Mat ℝ} {v : Poly} {a b c d l m : ℝ}

def Diagonalized (A M : Mat ℝ) : Prop := ∃ u : Ix → ℝ, transform A M = diagonal u

lemma diagonalized_iff : Diagonalized A M ↔ ∀ i j, i ≠ j → transform A M i j = 0 := by
  constructor
  · rintro ⟨u,e⟩ i j h
    rw [e,diagonal_apply_ne _ h]
  intro h
  refine ⟨fun i => transform A M i i,?_⟩
  ext i j
  by_cases e : i = j
  · subst j; simp
  rw [h _ _ e,diagonal_apply_ne _ e]

lemma Diagonalized.sq (h : Diagonalized A M) (ha : Orth A) : Diagonalized A (M*M) := by
  obtain ⟨u,hu⟩ := h
  exact ⟨fun i => u i*u i,by rw [transform_mul ha,hu,diagonal_mul_diagonal]⟩

lemma Diagonalized.within {T : Mat ℝ} (hm : Diagonalized A M) (hn : Diagonalized A N)
    (ht : Within M N T) : Diagonalized A T := by
  obtain ⟨a,b,rfl⟩ := ht
  apply diagonalized_iff.mpr
  intro i j h
  rw [transform_add,transform_scale,transform_scale,Matrix.add_apply,
    Matrix.smul_apply,Matrix.smul_apply,diagonalized_iff.mp hm _ _ h,
    diagonalized_iff.mp hn _ _ h,smul_zero,smul_zero,zero_add]

lemma diagonal_of_square (hm : Sym M) (hb : b ≠ 0) (he : M*M = a • M+b • N) :
    ∃ A : Mat ℝ, Orth A ∧ Diagonalized A M ∧ Diagonalized A N := by
  obtain ⟨A,u,ha,hu⟩ := spectral hm
  have hd : Diagonalized A M := ⟨u,hu⟩
  exact ⟨A,ha,hd,hd.within (hd.sq ha) (Within.solve_right hb he)⟩

lemma cm_diagonal (u : Ix → ℝ) :
    cm (diagonal u) = diagonal (fun i => (u i : ℂ)) := by
  ext i j
  by_cases h : i = j
  · subst j; simp [cm]
  · simp [cm,diagonal_apply_ne _ h]

lemma cm_jordan (M N : Mat ℝ) : cm (jordan M N) = jordan (cm M) (cm N) := by
  rw [jordan,jordan,cm_add,cm_mul,cm_mul]

lemma real_four (w : MatrixPencil v M N)
    (em : M*M = a • M+b • N) (en : N*N = c • M+d • N)
    (hb : b ≠ 0) (hc : c ≠ 0) (he : l*b+m*c = 0)
    (h : ¬Within M N (jordan M N)) (hv : v = C l*Q M^3+C m*Q N^3) :
    SixFamilies v := by
  obtain ⟨A,ha,⟨x,hx⟩,⟨y,hy⟩⟩ := diagonal_of_square w.left hb em
  have e₁ := congrArg cm em
  have e₂ := congrArg cm en
  have e₃ := congrArg cx hv
  rw [cm_mul,cm_add,cm_scale,cm_scale] at e₁ e₂
  simp only [map_add,map_mul,map_pow,cm_Q] at e₃
  have h₁ := congrArg cm hx
  have h₂ := congrArg cm hy
  rw [cm_transform,cm_diagonal] at h₁ h₂
  refine fourth_transport (l := l) (m := m) ha h₁ h₂
    (Or.inl ⟨fun i => by simp [bar],fun i => by simp [bar]⟩) e₁ e₂ ?_
    (by exact_mod_cast hc) (by exact_mod_cast he) ?_
  · intro hj
    apply h
    apply cm_within w.left w.right (w.left.jprod w.right)
    rw [cm_jordan]
    exact hj
  simpa only [cx,map_C,Complex.ofRealHom_eq_coe] using e₃

lemma cubes_generated (M N : Mat ℝ) (l m : ℝ) :
    Generated (Q M) (Q N) 3 (C l*Q M^3+C m*Q N^3) :=
  (((Generated.first ..).pow 3).scale l).add (((Generated.second ..).pow 3).scale m)

theorem real_cubes_classification {v : Poly} (h : realCubes v) : SixFamilies v := by
  obtain ⟨X,Y,l,m,w,hl,hm,e⟩ := h
  obtain ⟨M,N,w',rfl,rfl⟩ := MatrixPencil.realize w
  obtain ⟨⟨a,b,em⟩,⟨c,d,en⟩⟩ := w'.cubes hl hm e
  by_cases hj : Within M N (jordan M N)
  · exact w'.closed ⟨a,b,em⟩ hj ⟨c,d,en⟩ (e.symm ▸ cubes_generated M N l m)
  have he := (w'.cross e em en).resolve_right hj
  by_cases hb : b = 0
  · have hc : c = 0 := by
      rw [hb,mul_zero,zero_add] at he
      exact (mul_eq_zero.mp he).resolve_left hm
    rw [hb,zero_smul,add_zero] at em
    rw [hc,zero_smul,zero_add] at en
    exact scalar_quadrics w' em en e
  have hc : c ≠ 0 := by
    intro h'
    rw [h',mul_zero,add_zero] at he
    exact mul_ne_zero hl hb he
  exact real_four w' em en hb hc he hj e

end Heat.Normal
