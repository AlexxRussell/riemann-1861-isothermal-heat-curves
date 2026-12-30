module

public import Heat.Pencil.RealCubes
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

@[expose] public section

/-! Complex symmetric projections of ranks one and two, and the nilpotent
case of the conjugate-cube decomposition. -/

noncomputable section
namespace Heat.Normal
open MvPolynomial Matrix

variable {M N T : Mat ℂ} {v : Poly}

lemma projector_line (hp : Proj T) (hn : T ≠ 0) (hr : T.rank ≤ 1) :
    ∃ u : Ix → ℂ, u ⬝ᵥ u ≠ 0 ∧ T = onto u := by
  obtain ⟨j,hj⟩ : ∃ j, T.col j ≠ 0 := by
    by_contra! h
    apply hn
    ext i j
    exact congrFun (h j) i
  let u := T.col j
  have hpu : T *ᵥ u = u := by
    unfold u
    rw [← mulVec_single_one,mulVec_mulVec,hp.2]
  have he (k : Ix) : u ⬝ᵥ T.col k = u k := by
    rw [← mulVec_single_one,← hp.1.trans]
    rw [dotProduct_transpose_mulVec,hpu,single_dotProduct,one_mul]
  have hs : Submodule.span ℂ ({u} : Set (Ix → ℂ)) = Submodule.span ℂ (Set.range T.col) := by
    apply Submodule.eq_of_le_of_finrank_le (Submodule.span_mono (Set.singleton_subset_iff.mpr
      (show u ∈ Set.range T.col from ⟨j,rfl⟩)))
    rw [finrank_span_singleton hj]
    exact hr
  have hc (k : Ix) : ∃ t : ℂ, t • u = T.col k := by
    apply Submodule.mem_span_singleton.mp
    rw [hs]
    exact Submodule.subset_span ⟨k,rfl⟩
  have hne : u ⬝ᵥ u ≠ 0 := by
    intro hz
    apply hj
    change u = 0
    funext i
    obtain ⟨t,ht⟩ := hc i
    rw [← he i,← ht,dotProduct_smul,hz,smul_zero]
    rfl
  refine ⟨u,hne,?_⟩
  ext i k
  obtain ⟨t,ht⟩ := hc k
  have e := he k
  rw [← ht,dotProduct_smul,smul_eq_mul] at e
  change T.col k i = u i*u k/(u ⬝ᵥ u)
  rw [← ht,Pi.smul_apply,smul_eq_mul,← e]
  field_simp

lemma projector_shape (hp : Proj T) (hn : T ≠ 0) (ho : T ≠ 1) :
    ∃ u : Ix → ℂ, u ⬝ᵥ u ≠ 0 ∧ (T = onto u ∨ T = 1 - onto u) := by
  have he : T*(1-T) = 0 := by rw [mul_sub,mul_one,hp.2,sub_self]
  have hr := Matrix.rank_add_rank_le_card_of_mul_eq_zero he
  rw [show Fintype.card Ix = 3 from Fintype.card_fin 3] at hr
  by_cases h : T.rank ≤ 1
  · obtain ⟨u,hu,e⟩ := projector_line hp hn h
    exact ⟨u,hu,Or.inl e⟩
  obtain ⟨u,hu,e⟩ := projector_line hp.complement (sub_ne_zero.mpr ho.symm) (by omega)
  exact ⟨u,hu,Or.inr (by rw [← e,sub_sub_cancel])⟩

lemma square_zero_harmonic (hm : Sym M) (he : M*M = 0) : L (Q M^3) = 0 := by
  have hn : IsNilpotent M := ⟨2,by rw [pow_two,he]⟩
  have ht : tr M = 0 := by
    have e := (Matrix.isNilpotent_trace_of_isNilpotent hn).eq_zero
    rwa [Matrix.trace,Fin.sum_univ_three] at e
  rw [L_cube,LQ _ hm,GQ _ _ hm hm,ht,he,Q_zero,mul_zero,map_zero,mul_zero,mul_zero,mul_zero,
    zero_add]

lemma conjP_involutive (f : P ℂ) : conjP (conjP f) = f := by
  have he : bar.comp bar = RingHom.id ℂ := by ext; simp [bar]
  rw [conjP,MvPolynomial.map_map,he,MvPolynomial.map_id]

lemma real_of_conjugates {l m : ℂ} {p : P ℂ}
    (e : cx v = C l*p^3+C m*(conjP p)^3) : realPart v (C (l+bar m)*p^3) := by
  have h := congrArg conjP e
  rw [conj_cx,map_add,map_mul,map_mul,map_pow,map_pow,conjP_involutive] at h
  have hc (t : ℂ) : conjP (C t) = C (bar t) := map_C _ _
  rw [hc,hc] at h
  change cx v = C (1/2:ℂ) * (C (l+bar m)*p^3+conjP (C (l+bar m)*p^3))
  rw [map_mul,hc,map_add,map_add,map_add,show bar (bar m) = m by simp [bar],map_pow]
  have e' : 2*cx v = (C l+C (bar m))*p^3 + (C (bar l)+C m)*conjP p^3 := by
    linear_combination e+h
  rw [← e',← map_ofNat (C : ℂ →+* P ℂ) 2,← mul_assoc,← map_mul]
  norm_num

theorem complex_scalar {a l m : ℂ} (w : MatrixPencil (cx v) M N)
    (hconj : Q N = conjP (Q M)) (hm : M*M = a • M)
    (e : cx v = C l*Q M^3 + C m*Q N^3) (hq : L (L v) ≠ 0) :
    SixFamilies v := by
  rw [hconj] at e
  by_cases ha : a = 0
  · rw [ha,zero_smul] at hm
    have h := square_zero_harmonic w.left hm
    have hz : cx (L v) = 0 := by
      rw [← show L (cx v) = cx (L v) from L_map _ _,e,L_add,L_scale,L_scale,← map_pow,
        show L (conjP (Q M^3)) = conjP (L (Q M^3)) from L_map _ _,h,map_zero,
        mul_zero,mul_zero,zero_add]
    exact (cx_ne (show L v ≠ 0 by intro h; apply hq; rw [h,L_zero]) hz).elim
  let P := a⁻¹ • M
  have hp : Proj P := by
    refine ⟨w.left.smul _,?_⟩
    rw [Matrix.smul_mul,Matrix.mul_smul,hm,inv_smul_smul₀ ha]
  have hn : P ≠ 0 := smul_ne_zero (inv_ne_zero ha) (Q_ne w.base.first)
  have he : Q M = C a*Q P := by
    unfold P
    rw [Q_scale,← mul_assoc,← map_mul,mul_inv_cancel₀ ha,map_one,one_mul]
  have ho : P ≠ 1 := by
    intro h
    have hc : conjP (Q (1:Mat ℂ)) = Q 1 := by
      rw [conjP,map_Q]
      congr 1
      ext i j
      simp [Matrix.one_apply]
    rw [h] at he
    apply w.base.flip.linear_independent (bar a / a)
    rw [hconj,he,map_mul,hc,conjP,map_C,← mul_assoc,← map_mul,div_mul_cancel₀ _ ha]
  obtain ⟨u,hu,hu'⟩ := projector_shape hp hn ho
  apply Second.direct
  refine Or.inr ⟨u,(l+bar m)*a^3,P,hu,hu',?_⟩
  have hr := real_of_conjugates e
  rwa [he,mul_pow,← mul_assoc,← map_pow,← map_mul] at hr

end Heat.Normal
