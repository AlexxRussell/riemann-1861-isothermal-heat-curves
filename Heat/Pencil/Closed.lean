module

public import Heat.Pencil.Cyclic

@[expose] public section

/-! A Jordan-closed pencil contains a traceless generator whose square
provides a second independent generator. -/

noncomputable section
namespace Heat.Normal
open MvPolynomial Matrix

variable {M N T U : Mat ℝ} {v : Poly}

lemma Sym.trace_square {T : Mat ℝ} (ht : Sym T) (e : tr (T*T) = 0) : T = 0 := by
  have he : ∑ i, ∑ j, (T i j)^2 = 0 := by
    have h : (∑ i, ∑ j, (T i j)^2) = ∑ i, (T*T) i i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro j _
      rw [ht j i,pow_two]
    rwa [h,Fin.sum_univ_three]
  ext i j
  have h₁ := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (T i j))).mp he i (Finset.mem_univ _)
  have h₂ := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (T i j))).mp h₁ j
    (Finset.mem_univ _)
  exact sq_eq_zero_iff.mp h₂

lemma traceless_basis (w : MatrixPencil v M N) :
    ∃ T U : Mat ℝ, Sym T ∧ T ≠ 0 ∧ tr T = 0 ∧
      Within M N T ∧ Within M N U ∧ Within T U M ∧ Within T U N := by
  by_cases h : tr M = 0
  · exact ⟨M,N,w.left,Q_ne w.base.first,h,Within.first ..,Within.second ..,
      Within.first ..,Within.second ..⟩
  let t := tr N / tr M
  let T := N - t • M
  have hn : T ≠ 0 := by
    intro e
    apply w.base.flip.linear_independent t
    rw [← Q_scale,sub_eq_zero.mp e]
  have e : tr T = 0 := by
    have h' : t * tr M = tr N := div_mul_cancel₀ _ h
    simp only [T,tr,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul] at h' ⊢
    linear_combination -h'
  exact ⟨T,M,w.right.sub (w.left.scale _),hn,e,
    (Within.second _ _).sub ((Within.first _ _).smul _),Within.first ..,
    Within.second ..,⟨1,t,by rw [one_smul]; exact (sub_add_cancel _ _).symm⟩⟩

theorem MatrixPencil.closed (w : MatrixPencil v M N)
    (ha : Within M N (M*M)) (hab : Within M N (jordan M N)) (hb : Within M N (N*N))
    (h : Generated (Q M) (Q N) 3 v) : SixFamilies v := by
  obtain ⟨T,U,ht,hn,htr,hT,hU,hM,hN⟩ := traceless_basis w
  have hsq := (hT.sq_closed ha hab hb).change hM hN
  have hj := (hT.jordan_closed hU ha hab hb).change hM hN
  have h₃ := hsq.triple hj
  obtain ⟨a,b,e⟩ := hsq
  have hne : b ≠ 0 := by
    intro he
    rw [he,zero_smul,add_zero] at e
    apply hn
    apply ht.trace_square
    rw [e]
    simp only [tr,Matrix.smul_apply,smul_eq_mul] at htr ⊢
    linear_combination a*htr
  exact cyclic_basis ht e hne h₃ (h.change hM.plane.generated hN.plane.generated)

lemma MatrixPencil.realize {v A B : Poly} (w : Pencil v A B) :
    ∃ M N : Mat ℝ, MatrixPencil v M N ∧ A = Q M ∧ B = Q N := by
  have e := Q_Hess w.degA
  have f := Q_Hess w.degB
  exact ⟨Hess A,Hess B,⟨Hess_sym _,Hess_sym _,by rw [e,f]; exact w⟩,e.symm,f.symm⟩

lemma scale_to_projection {a : ℝ} (hm : Sym M) (hn : M ≠ 0) (e : M*M = a • M) :
    a ≠ 0 ∧ Proj (a⁻¹ • M) ∧ Q M = C a*Q (a⁻¹ • M) := by
  have ha : a ≠ 0 := by
    intro h; apply hn
    apply hm.square_zero
    rw [e,h,zero_smul]
  refine ⟨ha,⟨hm.scale _,?_⟩,?_⟩
  · rw [Matrix.smul_mul,Matrix.mul_smul,e,inv_smul_smul₀ ha]
  · rw [Q_scale,← mul_assoc,← map_mul,mul_inv_cancel₀ ha,map_one,one_mul]

lemma scalar_quadrics {a b c d : ℝ} (w : MatrixPencil v M N)
    (hm : M*M = a • M) (hn : N*N = b • N) (e : v = C c*Q M^3 + C d*Q N^3) :
    SixFamilies v := by
  obtain ⟨_,hm',em⟩ := scale_to_projection w.left (Q_ne w.base.first) hm
  obtain ⟨_,hn',en⟩ := scale_to_projection w.right (Q_ne w.base.second) hn
  apply Second.direct
  refine Or.inl ⟨_,_,c*a^3,d*b^3,hm',hn',?_⟩
  rw [e,em,en]
  simp only [map_mul,map_pow]
  ring

end Heat.Normal
