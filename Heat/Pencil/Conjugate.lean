module

public import Heat.Pencil.ComplexProjection
public import Heat.Pencil.Joint

@[expose] public section

/-! Conjugate pairs of cubes. Closure under the Jordan product descends
to the real plane. In the other case a nonzero cross coefficient forces
commutation, hence simultaneous diagonalization over the reals. -/

noncomputable section
namespace Heat.Normal
open MvPolynomial Matrix

variable {M N : Mat ℝ} {v : Poly} {a b c d l m : ℂ}

def plusQ (M N : Mat ℝ) := cm M + Complex.I • cm N
def minusQ (M N : Mat ℝ) := cm M - Complex.I • cm N

lemma Q_plus (M N : Mat ℝ) : Q (plusQ M N) = cx (Q M) + C Complex.I*cx (Q N) := by
  rw [plusQ,Q_add,Q_scale,cm_Q,cm_Q]

lemma Q_minus (M N : Mat ℝ) : Q (minusQ M N) = cx (Q M) - C Complex.I*cx (Q N) := by
  rw [minusQ,Q_sub,Q_scale,cm_Q,cm_Q]

lemma Q_pair (M N : Mat ℝ) : Q (minusQ M N) = conjP (Q (plusQ M N)) := by
  have hi : conjP (C Complex.I) = -C Complex.I := by simp [conjP,bar]
  rw [Q_minus,Q_plus,map_add,map_mul,conj_cx,conj_cx,hi,neg_mul,sub_eq_add_neg]

lemma MatrixPencil.pair (w : MatrixPencil v M N) :
    MatrixPencil (cx v) (plusQ M N) (minusQ M N) := by
  refine ⟨(cm_sym w.left).add ((cm_sym w.right).smul _),
    (cm_sym w.left).sub ((cm_sym w.right).smul _),?_⟩
  have hn : Complex.I ≠ -Complex.I := by
    intro h
    have e := congrArg Complex.im h
    norm_num at e
  rw [Q_plus,Q_minus]
  simpa only [map_neg,neg_mul,sub_eq_add_neg] using w.base.complexify.secant hn

lemma pair_closed (w : MatrixPencil v M N) (hg : Generated (Q M) (Q N) 3 v)
    (hs : Within (plusQ M N) (minusQ M N) (plusQ M N*plusQ M N))
    (hj : Within (plusQ M N) (minusQ M N) (jordan (plusQ M N) (minusQ M N)))
    (ht : Within (plusQ M N) (minusQ M N) (minusQ M N*minusQ M N)) :
    SixFamilies v := by
  have hp : Within (cm M) (cm N) (plusQ M N) := ⟨1,Complex.I,by rw [one_smul]; rfl⟩
  have hq : Within (cm M) (cm N) (minusQ M N) :=
    ⟨1,-Complex.I,by rw [one_smul,neg_smul,← sub_eq_add_neg]; rfl⟩
  have hm : Within (plusQ M N) (minusQ M N) (cm M) := by
    refine ⟨1/2,1/2,?_⟩
    ext i j
    simp only [plusQ,minusQ,Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,smul_eq_mul]
    ring
  have hn : Within (plusQ M N) (minusQ M N) (cm N) := by
    refine ⟨-Complex.I/2,Complex.I/2,?_⟩
    ext i j
    simp only [plusQ,minusQ,Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,smul_eq_mul]
    linear_combination cm N i j * Complex.I_sq
  refine w.closed (cm_within w.left w.right w.left.sq ?_)
    (cm_within w.left w.right (w.left.jprod w.right) ?_)
    (cm_within w.left w.right w.right.sq ?_) hg
  · rw [cm_mul]
    exact (hm.sq_closed hs hj ht).change hp hq
  · rw [cm_jordan]
    exact (hm.jordan_closed hn hs hj ht).change hp hq
  · rw [cm_mul]
    exact (hn.sq_closed hs hj ht).change hp hq

lemma pair_commute (hb : b ≠ 0)
    (h : plusQ M N*plusQ M N = a • plusQ M N + b • minusQ M N) : M*N = N*M := by
  have e : plusQ M N*(plusQ M N*plusQ M N) =
      (plusQ M N*plusQ M N)*plusQ M N := (Matrix.mul_assoc ..).symm
  rw [h,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.mul_smul,Matrix.smul_mul] at e
  have g : plusQ M N * minusQ M N = minusQ M N * plusQ M N := by
    ext i j
    have ht := congrArg (fun T : Mat ℂ => T i j) (add_left_cancel e)
    exact mul_left_cancel₀ hb ht
  apply cm_inj
  rw [cm_mul,cm_mul]
  ext i j
  have eq := congrArg (fun T : Mat ℂ => T i j) g
  simp only [plusQ,minusQ,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_add,Matrix.add_mul,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
    smul_eq_mul] at eq
  apply mul_left_cancel₀ (mul_ne_zero (two_ne_zero : (2:ℂ) ≠ 0) Complex.I_ne_zero)
  linear_combination -eq

lemma pair_diagonal {A : Mat ℝ} {u w : Ix → ℝ}
    (hx : transform A M = diagonal u) (hy : transform A N = diagonal w) :
    transform (cm A) (plusQ M N) = diagonal (fun i => (u i:ℂ)+Complex.I*w i) ∧
    transform (cm A) (minusQ M N) = diagonal (fun i => (u i:ℂ)-Complex.I*w i) := by
  rw [plusQ,minusQ,transform_add,transform_sub,transform_scale,← cm_transform,
    ← cm_transform,hx,hy,cm_diagonal,cm_diagonal]
  constructor <;> ext i j <;> by_cases h : i = j
  all_goals first | subst j; simp | simp [diagonal_apply_ne _ h]

theorem conjugate_classification (h : conjugateCubes v) (hq : L (L v) ≠ 0) :
    SixFamilies v := by
  obtain ⟨X,Y,l,m,w,hg,hl,hm,e⟩ := h
  obtain ⟨M,N,w',rfl,rfl⟩ := MatrixPencil.realize w
  rw [← Q_plus,← Q_minus] at e
  obtain ⟨⟨a,b,em⟩,⟨c,d,en⟩⟩ := w'.pair.cubes hl hm e
  by_cases hj : Within (plusQ M N) (minusQ M N) (jordan (plusQ M N) (minusQ M N))
  · exact pair_closed w' hg ⟨a,b,em⟩ hj ⟨c,d,en⟩
  have he := (w'.pair.cross e em en).resolve_right hj
  by_cases hb : b = 0
  · rw [hb,zero_smul,add_zero] at em
    exact complex_scalar w'.pair (Q_pair M N) em e hq
  have hc : c ≠ 0 := by
    intro h'
    rw [h',mul_zero,add_zero] at he
    exact mul_ne_zero hl hb he
  obtain ⟨A,ha,⟨u,hx⟩,⟨z,hy⟩⟩ := joint_diagonal w'.left w'.right (pair_commute hb em)
  obtain ⟨h₁,h₂⟩ := pair_diagonal hx hy
  exact fourth_transport ha h₁ h₂ (Or.inr (fun i => by simp [bar,sub_eq_add_neg]))
    em en hj hc he e

end Heat.Normal
