module

public import Heat.Normal.Parameter

@[expose] public section

/-!
# Homogeneous identities for the Lüroth parameter

A single nonconstant homogeneous fraction A/B represents p/q² and v/q³.
The equalities obtained below hold in the polynomial ring, even on q=0.
-/

noncomputable section
namespace Heat.Normal
open MvPolynomial

def binaryEval {K : Type} [CommRing K] (p : Polynomial K) (m : ℕ) (A B : P K) : P K :=
  ∑ i ∈ Finset.range (m+1), C (p.coeff i) * (A^i * B^(m-i))

lemma binaryEval_integral {T : Field3} {n : ℕ} {A B : Poly}
    (ha : IntegralForm T n A) (hb : IntegralForm T n B) (p : Polynomial ℝ) (m : ℕ) :
    IntegralForm T (n*m) (binaryEval p m A B) := by
  apply IntegralForm.sum
  intro i hi
  have h : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have he := ((ha.pow i).mul (hb.pow (m-i))).scale (p.coeff i)
  rw [← Nat.mul_add, Nat.add_sub_of_le h] at he
  exact he

lemma binaryEval_map {K F : Type} [Field K] [Field F] [Algebra K F]
    (φ : P K →ₐ[K] F) {A B : P K} (hb : φ B ≠ 0) (p : Polynomial K)
    {m : ℕ} (hm : p.natDegree ≤ m) :
    φ (binaryEval p m A B) = Polynomial.aeval (φ A / φ B) p * φ B^m := by
  rw [binaryEval, map_sum, Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hm), Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have h : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hc : φ (C (p.coeff i)) = algebraMap K F (p.coeff i) := φ.commutes _
  rw [map_mul, hc, map_mul, map_pow, map_pow, Algebra.smul_def, div_pow, mul_assoc,
    div_mul_eq_mul_div, ← mul_div_assoc, ← mul_assoc]
  rw [show φ B^m = φ B^(m-i) * φ B^i by rw [← pow_add, Nat.sub_add_cancel h]]
  field_simp

def height (r : RatFunc ℝ) := max r.num.natDegree r.denom.natDegree

/-- Numerator and denominator after homogenizing an outer rational function. -/
structure Presentation (A B p q : Poly) (r : RatFunc ℝ) : Prop where
  den : binaryEval r.denom (height r) A B ≠ 0
  eqn : p * binaryEval r.denom (height r) A B = q * binaryEval r.num (height r) A B

theorem Parameter.lift_ratio {T : Field3} {φ : Poly →ₐ[ℝ] RatFunc ℝ} (u : Parameter T φ)
    (hφ : Faithful T φ) {n : ℕ} {p q : Poly}
    (hp : IntegralForm T n p) (hq : IntegralForm T n q) (hn : q ≠ 0) :
    ∃ r, Presentation u.A u.B p q r := by
  have hq' := hq.ne_zero hφ hn
  obtain ⟨r,he⟩ := u.parametrizes hp hq hq'
  have hm : Polynomial.aeval (φ u.A / φ u.B) r.denom ≠ 0 :=
    fun h => u.transcendental ⟨r.denom,r.denom_ne_zero,h⟩
  have hd := binaryEval_map φ (A := u.A) u.den r.denom (le_max_right r.num.natDegree _)
  have hu := binaryEval_map φ (A := u.A) u.den r.num (le_max_left _ r.denom.natDegree)
  refine ⟨r, ⟨?_, ?_⟩⟩
  · intro e
    unfold height at e
    rw [e, map_zero] at hd
    exact (mul_ne_zero hm (pow_ne_zero _ u.den)) hd.symm
  · apply (hp.mul (binaryEval_integral u.hA u.hB r.denom (height r))).lift_eq
      (hq.mul (binaryEval_integral u.hA u.hB r.num (height r))) hφ
    unfold height
    rw [map_mul, map_mul, hd, hu, ← mul_assoc, ← mul_assoc]
    have h := (div_eq_div_iff hq' hm).mp he
    rw [h, mul_comm _ (φ q)]

structure RationalPair (v p q : Poly) where
  degree : ℕ
  A : Poly
  B : Poly
  degA : A.IsHomogeneous degree
  degB : B.IsHomogeneous degree
  den : B ≠ 0
  independent : ∀ c : ℝ, A ≠ C c * B
  first : RatFunc ℝ
  second : RatFunc ℝ
  first_eq : Presentation A B p (q^2) first
  second_eq : Presentation A B v (q^3) second

theorem rational_pair (v : Poly) (hv : v.IsHomogeneous 6)
    (had : Admissible v) (h : ¬dependentQuartic (lap v)) :
    Nonempty (RationalPair v (lap v) (lap (lap v))) := by
  let p := lap v
  let q := lap p
  let T := tangent p
  have hp : IntegralForm T 4 p := by
    refine ⟨lap_homogeneous hv, ?_⟩
    rw [show T = tangent p from rfl, tangent_transport]
    simp only [jac]
    ring
  have hq : IntegralForm T 2 q := by
    refine ⟨lap_homogeneous hp.degree, ?_⟩
    unfold q T
    rw [tangent_transport]
    simp only [jac]
    ring
  have hv' : IntegralForm T 6 v := ⟨hv,by rw [show T = tangent p from rfl, tangent_transport]; exact had⟩
  have hne : q ≠ 0 := fun e => h (Or.inl e)
  have hn : ∀ c : ℝ, p ≠ C c * q^2 := fun c e => h (Or.inr ⟨c,e⟩)
  have ha : ∃ a, transverse p a ≠ 0 := by
    by_contra! e
    exact h (no_transverse hp.degree e)
  obtain ⟨a,ha⟩ := ha
  obtain ⟨φ,hφ⟩ := faithful_tangent p a ha
  obtain ⟨u⟩ := parameter_exists hφ hp (hq.pow 2) (pow_ne_zero 2 hne) hn
  obtain ⟨r,hr⟩ := u.lift_ratio hφ hp (hq.pow 2) (pow_ne_zero 2 hne)
  obtain ⟨s,hs⟩ := u.lift_ratio hφ hv' (hq.pow 3) (pow_ne_zero 3 hne)
  refine ⟨⟨u.degree,u.A,u.B,u.hA.degree,u.hB.degree,?_,?_,r,s,hr,hs⟩⟩
  · intro he
    exact u.den (by rw [he, map_zero])
  · intro c he
    have hc := u.transcendental
    rw [he, map_mul, cut_const, mul_div_cancel_right₀ _ u.den] at hc
    exact hc (isAlgebraic_algebraMap (x := c))

end Heat.Normal
