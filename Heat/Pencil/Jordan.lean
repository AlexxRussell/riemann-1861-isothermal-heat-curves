module

public import Heat.Pencil.Closed
public import Heat.Pencil.CubicForm

@[expose] public section

/-! The tangent case. The endomorphism N ↦ PN + NP of the pencil has
minimal polynomial dividing X(X−1)(X−2) when P is idempotent. -/

noncomputable section
namespace Heat.Normal
open MvPolynomial Matrix

variable {M N P : Mat ℝ} {v : Poly}

lemma independent_zero (hp : P ≠ 0) (hi : ∀ t : ℝ, N ≠ t • P)
    {a b : ℝ} (he : a • P+b • N = 0) : a = 0 ∧ b = 0 := by
  have hb : b = 0 := by
    by_contra h
    have e : b • N = (-a) • P := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right he
    apply hi (b⁻¹*(-a))
    rw [mul_smul,← e,inv_smul_smul₀ h]
  rw [hb,zero_smul,add_zero] at he
  exact ⟨(smul_eq_zero.mp he).resolve_right hp,hb⟩

lemma jordan_add (P M N : Mat ℝ) : jordan P (M+N) = jordan P M + jordan P N := by
  rw [jordan,jordan,jordan,Matrix.mul_add,Matrix.add_mul]
  abel

lemma jordan_scale (P M : Mat ℝ) (t : ℝ) : jordan P (t • M) = t • jordan P M := by
  rw [jordan,jordan,Matrix.mul_smul,Matrix.smul_mul,smul_add]

lemma jordan_self (hp : Proj P) : jordan P P = (2:ℝ) • P := by
  rw [two_smul,jordan,hp.2]

lemma jordan_polynomial (hp : Proj P) (N : Mat ℝ) :
    jordan P (jordan P (jordan P N)) - (3:ℝ) • jordan P (jordan P N) +
      (2:ℝ) • jordan P N = 0 := by
  have he : jordan P (jordan P N) = jordan P N + (2:ℝ) • (P*N*P) := by
    rw [jordan,jordan,Matrix.mul_add,Matrix.add_mul,← Matrix.mul_assoc P P,
      Matrix.mul_assoc N P P,hp.2,← Matrix.mul_assoc P N P,two_smul]
    abel
  have hf : jordan P (P*N*P) = (2:ℝ) • (P*N*P) := by
    rw [jordan,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc (P*N) P P,hp.2,two_smul]
  rw [he,jordan_add,jordan_scale,hf,he]
  ext i j
  simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.zero_apply]
  ring

lemma jordan_eigenvalues (hp : Proj P) (hne : P ≠ 0) (hi : ∀ t : ℝ, N ≠ t • P)
    {a b : ℝ} (e : jordan P N = a • P + b • N) :
    (b = 2 ∧ a = 0) ∨ b = 0 ∨ b = 1 := by
  have h : (a*b*(b-1)) • P + (b*(b-1)*(b-2)) • N = 0 := by
    refine Eq.trans ?_ (jordan_polynomial hp N)
    simp only [e,jordan_add,jordan_scale,jordan_self hp]
    ext i j
    simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    ring
  obtain ⟨ha,hb⟩ := independent_zero hne hi h
  rcases mul_eq_zero.mp hb with h' | h'
  · exact Or.inr ((mul_eq_zero.mp h').imp_right sub_eq_zero.mp)
  have h₂ := sub_eq_zero.mp h'
  exact Or.inl ⟨h₂,by rw [h₂] at ha; linarith⟩

lemma jordan_eigenvector (hp : Proj P) (hne : P ≠ 0) (hi : ∀ t : ℝ, N ≠ t • P)
    (h : Within P N (jordan P N)) :
    ∃ δ t : ℝ, (δ = 1 ∨ δ = 0 ∨ δ = 1/2) ∧
      jordan P (N-t • P) = (2*δ) • (N-t • P) := by
  obtain ⟨a,b,e⟩ := h
  have h' (δ t : ℝ) (hδ : b = 2*δ) (ht : a = (2-b)*t) :
      jordan P (N-t • P) = (2*δ) • (N-t • P) := by
    rw [sub_eq_add_neg,← neg_smul,jordan_add,jordan_scale,jordan_self hp,e,ht,hδ]
    ext i j
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    ring
  rcases jordan_eigenvalues hp hne hi e with ⟨rfl,rfl⟩ | rfl | rfl
  · exact ⟨1,0,Or.inl rfl,h' _ _ (by norm_num) (by norm_num)⟩
  · exact ⟨0,a/2,Or.inr (Or.inl rfl),h' _ _ (by norm_num) (by ring)⟩
  exact ⟨1/2,a,Or.inr (Or.inr rfl),h' _ _ (by norm_num) (by ring)⟩

lemma projection_tangent (w : MatrixPencil v M N)
    {m a b : ℝ} (hm : M*M = m • M) (hj : Within M N (jordan M N))
    (e : v = C a*Q M^3 + C b*(Q M^2*Q N)) : SixFamilies v := by
  obtain ⟨hn,hp,he⟩ := scale_to_projection w.left (Q_ne w.base.first) hm
  let P := m⁻¹ • M
  have hnp : P ≠ 0 := smul_ne_zero (inv_ne_zero hn) (Q_ne w.base.first)
  have hi (t : ℝ) : N ≠ t • P := by
    intro h
    apply w.base.flip.linear_independent (t*m⁻¹)
    rw [← Q_scale,mul_smul]
    exact congrArg Q h
  have h : Within P N (jordan P N) := by
    have hM : Within P N M := ⟨m,0,by simp [P,hn]⟩
    have hN := Within.second P N
    have e' : jordan P N = m⁻¹ • jordan M N := by
      unfold P
      rw [jordan,jordan,Matrix.smul_mul,Matrix.mul_smul,smul_add]
    rw [e']
    exact (hj.change hM hN).smul _
  obtain ⟨δ,t,hδ,ht⟩ := jordan_eigenvector hp hnp hi h
  apply Third.direct
  refine ⟨P,(b*m^2) • (N-t • P),a*m^3 + b*m^2*t,δ,hp,
    (w.right.sub (hp.1.smul _)).smul _,hδ,?_,?_⟩
  · change jordan P _ = _
    rw [jordan_scale,ht,smul_comm]
  · rw [e,he]
    simp only [P,Q_scale,Q_sub,map_add,map_mul,map_pow]
    ring

lemma tangent_generated (M N : Mat ℝ) (a b : ℝ) :
    Generated (Q M) (Q N) 3 (C a*Q M^3 + C b*(Q M^2*Q N)) := by
  have h := Generated.first (Q M) (Q N)
  exact ((h.pow 3).scale a).add (((h.pow 2).mul (Generated.second ..)).scale b)

theorem tangent_classification {v : Poly} (h : tangentForm v) : SixFamilies v := by
  obtain ⟨A,B,a,b,w,e⟩ := h
  obtain ⟨M,N,w',rfl,rfl⟩ := MatrixPencil.realize w
  have hg : Generated (Q M) (Q N) 3 v := e.symm ▸ tangent_generated M N a b
  by_cases hb : b = 0
  · rw [hb,map_zero,zero_mul,add_zero] at e
    by_cases ha : a = 0
    · rw [e,ha,map_zero,zero_mul]
      exact (axial_first (Generated.zero ..)).direct
    obtain ⟨⟨c,d,ec⟩,h₃⟩ := w'.pure ha e
    by_cases hd : d = 0
    · rw [hd,zero_smul,add_zero] at ec
      obtain ⟨_,hp,he⟩ := scale_to_projection w'.left (Q_ne w.first) ec
      apply Second.direct
      refine Or.inl ⟨_,_,a*c^3,0,hp,hp,?_⟩
      rw [e,he,map_zero,zero_mul,add_zero,map_mul,map_pow,mul_pow,mul_assoc]
    exact cyclic_basis w'.left ec hd h₃ hg
  obtain ⟨⟨c,d,ec⟩,hj⟩ := w'.tangent hb e
  by_cases hd : d = 0
  · rw [hd,zero_smul,add_zero] at ec
    exact projection_tangent w' ec hj e
  exact cyclic_basis w'.left ec hd (Within.triple ⟨c,d,ec⟩ hj) hg

end Heat.Normal
