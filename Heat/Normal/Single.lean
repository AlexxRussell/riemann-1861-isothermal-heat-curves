module

public import Heat.Normal.Fibres

@[expose] public section

/-! A unique projective pole is real and both homogeneous denominators are
powers of the corresponding real fibre. -/

noncomputable section
namespace Heat.Normal
open MvPolynomial

lemma binaryEval_zero (A B : Poly) (p : Polynomial ℝ) : binaryEval p 0 A B = C (p.coeff 0) := by
  simp [binaryEval]

lemma PrimitivePair.first_positive {v p q : Poly} (u : PrimitivePair v p q)
    (hp : ∀ a : ℝ, p ≠ C a * q^2) : 0 < height u.first := by
  by_contra! h
  have he := u.first_eq.eqn
  have hd := u.first_eq.den
  rw [Nat.eq_zero_of_le_zero h,binaryEval_zero,binaryEval_zero] at he
  rw [Nat.eq_zero_of_le_zero h,binaryEval_zero] at hd
  have hn : u.first.denom.coeff 0 ≠ 0 := fun e => hd (by rw [e,map_zero])
  apply hp (u.first.num.coeff 0 / u.first.denom.coeff 0)
  apply mul_right_cancel₀ hd
  rw [he,mul_right_comm,← map_mul,div_mul_cancel₀ _ hn,mul_comm]

lemma positive_root {d : Polynomial ℝ} (h : 0 < d.natDegree) :
    ∃ z : ℂ, Polynomial.aeval z d = 0 := by
  have he : (d.map (algebraMap ℝ ℂ)).degree ≠ 0 := by
    intro e
    have hz := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr e.le
    rw [Polynomial.natDegree_map] at hz
    exact h.ne' hz
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root _ he
  exact ⟨z,by rw [Polynomial.aeval_def,Polynomial.eval₂_eq_eval_map]; exact hz⟩

lemma exists_pole {r : RatFunc ℝ} (h : 0 < height r) : ∃ t, Pole r t := by
  by_cases he : r.denom.natDegree < height r
  · exact ⟨none,he⟩
  obtain ⟨z,hz⟩ := positive_root (h.trans_le (not_lt.mp he))
  exact ⟨some z,hz⟩

lemma Pole.conj {r : RatFunc ℝ} {z : ℂ} (h : Pole r (some z)) : Pole r (some (bar z)) := by
  change Polynomial.aeval z r.denom = 0 at h
  change Polynomial.aeval (bar z) r.denom = 0
  have e := congrArg bar h
  simpa [Polynomial.aeval_eq_sum_range, Algebra.smul_def, bar] using e

lemma PrimitivePair.real_support {v p q : Poly} (u : PrimitivePair v p q)
    (hp : ∀ a : ℝ, p ≠ C a * q^2)
    (h : ∀ t s, u.support t → u.support s → t = s) :
    (∀ t, u.support t → t = none) ∨ ∃ c : ℝ, ∀ t, u.support t → t = some (c:ℂ) := by
  obtain ⟨t,ht⟩ := exists_pole (u.first_positive hp)
  cases t with
  | none => exact Or.inl (fun t e => h _ _ e (Or.inl ht))
  | some z =>
    have ez : bar z = z := Option.some.inj (h _ _ (Or.inl ht.conj) (Or.inl ht))
    obtain ⟨c,rfl⟩ := Complex.conj_eq_iff_real.mp ez
    exact Or.inr ⟨c,fun t e => h _ _ e (Or.inl ht)⟩

lemma single_root {d : Polynomial ℝ} (hd : d ≠ 0) (c : ℝ)
    (h : ∀ z : ℂ, Polynomial.aeval z d = 0 → z = c) :
    d = Polynomial.C d.leadingCoeff * (Polynomial.X - Polynomial.C c)^d.natDegree := by
  let f := d.map (algebraMap ℝ ℂ)
  have hf : f ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℝ ℂ).injective).mpr hd
  have hs := IsAlgClosed.splits f
  have hr : f.roots = Multiset.replicate f.roots.card (c:ℂ) := by
    apply Multiset.eq_replicate_card.mpr
    intro z hz
    apply h z
    rw [Polynomial.aeval_def,Polynomial.eval₂_eq_eval_map]
    exact (Polynomial.mem_roots hf).mp hz
  apply Polynomial.map_injective _ (algebraMap ℝ ℂ).injective
  change f = _
  refine hs.eq_prod_roots.trans ?_
  rw [hr,← hs.natDegree_eq_card_roots]
  simp [f,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow]

lemma binaryEval_power (A B : Poly) (hb : B ≠ 0) (n : ℕ) (c a : ℝ) (ha : a ≠ 0) :
    binaryEval (Polynomial.C a * (Polynomial.X - Polynomial.C c)^n) n A B =
      C a * (A - C c * B)^n := by
  let F := FractionRing Poly
  let φ : Poly →ₐ[ℝ] F := IsScalarTower.toAlgHom ℝ Poly F
  have hi : Function.Injective φ := IsFractionRing.injective Poly F
  have hn : φ B ≠ 0 := fun e => hb (hi (e.trans (map_zero φ).symm))
  have hd : (Polynomial.C a * (Polynomial.X - Polynomial.C c)^n).natDegree ≤ n := by
    rw [Polynomial.natDegree_C_mul ha,Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C]
    simp
  apply hi
  rw [binaryEval_map φ hn _ hd,map_mul,map_pow,map_sub,map_mul,map_pow,map_sub,map_mul,
    Polynomial.aeval_C,Polynomial.aeval_X,Polynomial.aeval_C]
  have he (x : ℝ) : φ (C x) = algebraMap ℝ F x := φ.commutes x
  rw [he,he,mul_assoc,← mul_pow,sub_mul,div_mul_cancel₀ _ hn]

lemma binaryEval_constant (A B : Poly) (n : ℕ) (a : ℝ) :
    binaryEval (Polynomial.C a) n A B = C a * B^n := by
  rw [binaryEval, Finset.sum_eq_single_of_mem 0 (by simp)]
  · simp
  intro i _ hi
  simp [Polynomial.coeff_C,hi]

lemma finite_den {r : RatFunc ℝ} {c : ℝ} (h : ∀ t, Pole r t → t = some (c:ℂ))
    (A B : Poly) (hb : B ≠ 0) :
    ∃ a : ℝ, a ≠ 0 ∧ binaryEval r.denom (height r) A B = C a * (A - C c * B)^height r := by
  have hd : r.denom.natDegree = height r := by
    apply Nat.le_antisymm (le_max_right _ _)
    exact not_lt.mp (fun he => by cases h none he)
  have e := single_root r.denom_ne_zero c (fun z hz => Option.some.inj (h _ hz))
  rw [hd] at e
  have ha := Polynomial.leadingCoeff_ne_zero.mpr r.denom_ne_zero
  exact ⟨_,ha,by nth_rw 1 [e]; exact binaryEval_power A B hb _ _ _ ha⟩

lemma infinite_den {r : RatFunc ℝ} (h : ∀ t, Pole r t → t = none) (A B : Poly) :
    ∃ a : ℝ, a ≠ 0 ∧ binaryEval r.denom (height r) A B = C a * B^height r := by
  have hd : r.denom.natDegree = 0 := by
    by_contra! he
    obtain ⟨z,hz⟩ := positive_root (Nat.pos_of_ne_zero he)
    cases h (some z) hz
  have e := Polynomial.eq_C_of_natDegree_eq_zero hd
  have ha : r.denom.coeff 0 ≠ 0 := fun hz => r.denom_ne_zero (e.trans (by rw [hz,map_zero]))
  exact ⟨_,ha,by nth_rw 1 [e]; exact binaryEval_constant A B _ _⟩

end Heat.Normal
