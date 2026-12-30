module

public import Heat.Normal.Primitive
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Ideal.Maximal
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section

/-! A pole of either univariate output is supported on the quadric. -/

noncomputable section
namespace Heat.Normal
open MvPolynomial

theorem binaryEval_infinity {K F : Type} [Field K] [Field F] [Algebra K F]
    (φ : P K →ₐ[K] F) (A B : P K) (h : φ B = 0) (p : Polynomial K) (n : ℕ) :
    φ (binaryEval p n A B) = algebraMap K F (p.coeff n) * φ A^n := by
  rw [binaryEval, map_sum, Finset.sum_eq_single_of_mem n (by simp)]
  · rw [Nat.sub_self, pow_zero, mul_one, map_mul, map_pow]
    exact congrArg (· * φ A^n) (φ.commutes _)
  · intro i hi hne
    have hlt : i < n := by rw [Finset.mem_range] at hi; omega
    simp only [map_mul, map_pow, h, zero_pow (Nat.sub_ne_zero_of_lt hlt), mul_zero]

lemma leading_nonzero (r : RatFunc ℝ) :
    r.num.coeff (height r) ≠ 0 ∨ r.denom.coeff (height r) ≠ 0 := by
  unfold height
  rcases le_or_gt r.num.natDegree r.denom.natDegree with h | h
  · right
    rw [max_eq_right h, Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr r.denom_ne_zero
  · left
    rw [max_eq_left h.le, Polynomial.coeff_natDegree]
    apply Polynomial.leadingCoeff_ne_zero.mpr
    exact fun he => by rw [he, Polynomial.natDegree_zero] at h; omega

lemma no_common_value {F : Type} [Field F] [Algebra ℝ F] (φ : Poly →ₐ[ℝ] F)
    {A B : Poly} (h : φ A ≠ 0 ∨ φ B ≠ 0) (r : RatFunc ℝ) :
    φ (binaryEval r.num (height r) A B) ≠ 0 ∨ φ (binaryEval r.denom (height r) A B) ≠ 0 := by
  by_cases hb : φ B = 0
  · have ha := h.resolve_right (not_not.mpr hb)
    rw [binaryEval_infinity φ A B hb, binaryEval_infinity φ A B hb]
    rcases leading_nonzero r with e | e
    · exact Or.inl (mul_ne_zero ((map_ne_zero _).mpr e) (pow_ne_zero _ ha))
    · exact Or.inr (mul_ne_zero ((map_ne_zero _).mpr e) (pow_ne_zero _ ha))
  · unfold height
    rw [binaryEval_map φ hb r.num (le_max_left _ _),
      binaryEval_map φ hb r.denom (le_max_right _ _)]
    rcases Polynomial.aeval_ne_zero_of_isCoprime r.isCoprime_num_denom (φ A / φ B) with hn | hd
    · exact Or.inl (mul_ne_zero hn (pow_ne_zero _ hb))
    · exact Or.inr (mul_ne_zero hd (pow_ne_zero _ hb))

theorem Presentation.coprime {A B p q : Poly} {r : RatFunc ℝ} (h : Presentation A B p q r)
    (hcop : IsRelPrime A B) :
    IsRelPrime (binaryEval r.denom (height r) A B) (binaryEval r.num (height r) A B) := by
  apply (UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors h.den).mpr
  intro π hd hn hp
  let I := Ideal.span ({π} : Set Poly)
  have : I.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  let F := FractionRing (Poly ⧸ I)
  let φ : Poly →ₐ[ℝ] F :=
    (IsScalarTower.toAlgHom ℝ (Poly ⧸ I) F).comp (Ideal.Quotient.mkₐ ℝ I)
  have hz (f : Poly) : φ f = 0 ↔ π ∣ f := by
    change algebraMap (Poly ⧸ I) F (Ideal.Quotient.mk I f) = 0 ↔ _
    rw [← map_zero (algebraMap (Poly ⧸ I) F), (IsFractionRing.injective (Poly ⧸ I) F).eq_iff,
      Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  have hne : φ A ≠ 0 ∨ φ B ≠ 0 := by
    by_contra! hzero
    exact hp.not_isUnit (hcop ((hz A).mp hzero.1) ((hz B).mp hzero.2))
  exact (no_common_value φ hne r).elim (fun e => e ((hz _).mpr hn)) (fun e => e ((hz _).mpr hd))

theorem Presentation.dvd {A B p q : Poly} {r : RatFunc ℝ} (h : Presentation A B p q r)
    (hcop : IsRelPrime A B) : binaryEval r.denom (height r) A B ∣ q :=
  (h.coprime hcop).dvd_of_dvd_mul_right (by rw [← h.eqn]; exact dvd_mul_left _ _)

lemma degree_binaryEval {K : Type} [CommRing K] {A B : P K} {n : ℕ}
    (ha : A.IsHomogeneous n) (hb : B.IsHomogeneous n) (p : Polynomial K) (m : ℕ) :
    (binaryEval p m A B).IsHomogeneous (n*m) := by
  apply IsHomogeneous.sum
  intro i hi
  have h : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have he := ((ha.pow i).mul (hb.pow (m-i))).C_mul (p.coeff i)
  rw [← Nat.mul_add, Nat.add_sub_of_le h] at he
  exact he

lemma PrimitivePair.first_degree {v p q : Poly} (u : PrimitivePair v p q)
    (hq : q.IsHomogeneous 2) (hne : q ≠ 0) :
    u.degree * height u.first ≤ 4 := by
  have hd := totalDegree_le_of_dvd_of_isDomain (u.first_eq.dvd u.coprime) (pow_ne_zero 2 hne)
  rw [(degree_binaryEval u.degA u.degB _ _).totalDegree u.first_eq.den,
    (hq.pow 2).totalDegree (pow_ne_zero 2 hne)] at hd
  exact hd

lemma PrimitivePair.second_degree {v p q : Poly} (u : PrimitivePair v p q)
    (hq : q.IsHomogeneous 2) (hne : q ≠ 0) :
    u.degree * height u.second ≤ 6 := by
  have hd := totalDegree_le_of_dvd_of_isDomain (u.second_eq.dvd u.coprime) (pow_ne_zero 3 hne)
  rw [(degree_binaryEval u.degA u.degB _ _).totalDegree u.second_eq.den,
    (hq.pow 3).totalDegree (pow_ne_zero 3 hne)] at hd
  exact hd

end Heat.Normal
