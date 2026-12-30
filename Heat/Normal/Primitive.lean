module

public import Heat.Normal.Reduction
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

@[expose] public section

/-!
# Removing common factors without a homogeneity assumption on the gcd

Dilation by two preserves the rational function. In a reduced fraction that
forces numerator and denominator to be eigenvectors for the same eigenvalue.
The coefficient of each monomial scales by two to its degree.
-/

noncomputable section
namespace Heat.Normal
open MvPolynomial

def dilation : Poly →ₐ[ℝ] Poly := MvPolynomial.aeval ((2:ℝ) • (X : Ix → Poly))

lemma dilation_hom {f : Poly} {n : ℕ} (h : f.IsHomogeneous n) :
    dilation f = C ((2:ℝ)^n) * f := by
  rw [dilation, h.aeval_smul, aeval_X_left_apply, C_mul']

lemma dilation_coeff (f : Poly) (d : Ix →₀ ℕ) :
    (dilation f).coeff d = (2:ℝ)^d.degree * f.coeff d := by
  induction f using MvPolynomial.induction_on' with
  | monomial e a =>
    have h : (monomial e a).IsHomogeneous e.degree := isHomogeneous_monomial a rfl
    rw [dilation_hom h, coeff_C_mul]
    by_cases he : d = e
    · rw [he]
    · simp [coeff_monomial, he]
  | add p q hp hq =>
    rw [map_add]
    simp [hp, hq, mul_add]

lemma dilation_support (f : Poly) : (dilation f).support = f.support := by
  ext d
  rw [mem_support_iff, mem_support_iff, dilation_coeff]
  simp

lemma dilation_ne {f : Poly} (hf : f ≠ 0) : dilation f ≠ 0 := by
  obtain ⟨d,hd⟩ := exists_coeff_ne_zero hf
  intro h
  have he := dilation_coeff f d
  rw [h] at he
  exact (mul_ne_zero (pow_ne_zero _ (by norm_num : (2:ℝ) ≠ 0)) hd) he.symm

lemma homogeneous_of_eigen {f : Poly} {c : ℝ} (hf : f ≠ 0)
    (he : dilation f = C c * f) : f.IsHomogeneous f.totalDegree := by
  have e (d : Ix →₀ ℕ) (hd : f.coeff d ≠ 0) : (2 : ℝ)^d.degree = c := by
    have eq := dilation_coeff f d
    rw [he, coeff_C_mul] at eq
    exact mul_right_cancel₀ hd eq.symm
  obtain ⟨m,hm⟩ := exists_coeff_ne_zero hf
  have hh : f.IsHomogeneous m.degree := by
    intro d hd
    have h' : d.degree = m.degree :=
      (pow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).injective ((e d hd).trans (e m hm).symm)
    simpa only [Finsupp.degree_eq_weight_one, Pi.one_def] using h'
  rwa [hh.totalDegree hf]

lemma homogeneous_of_dvd_dilation {f : Poly} (hf : f ≠ 0) (h : f ∣ dilation f) :
    f.IsHomogeneous f.totalDegree := by
  have hd : (dilation f).totalDegree = f.totalDegree := by
    simp only [MvPolynomial.totalDegree, dilation_support]
  obtain ⟨g,hg⟩ := h
  have hn : g ≠ 0 := by
    intro e
    exact dilation_ne hf (by rw [hg,e,mul_zero])
  rw [hg, totalDegree_mul_of_isDomain hf hn] at hd
  have h0 : g.totalDegree = 0 := by omega
  apply homogeneous_of_eigen (c := g.coeff 0) hf
  rw [hg, ← (totalDegree_eq_zero_iff_eq_C.mp h0), mul_comm]

lemma binaryEval_common {K : Type} [CommRing K] (A B g : P K) (p : Polynomial K) (m : ℕ) :
    binaryEval p m (g*A) (g*B) = g^m * binaryEval p m A B := by
  rw [binaryEval, binaryEval, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have h : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [mul_pow, mul_pow]
  conv_rhs => lhs; rw [← Nat.add_sub_of_le h, pow_add]
  ring

lemma Presentation.cancel {A B g p q : Poly} {r : RatFunc ℝ}
    (h : Presentation (g*A) (g*B) p q r) (hg : g ≠ 0) : Presentation A B p q r := by
  obtain ⟨hd,he⟩ := h
  rw [binaryEval_common] at hd
  rw [binaryEval_common, binaryEval_common, mul_left_comm, mul_left_comm q] at he
  exact ⟨right_ne_zero_of_mul hd, mul_left_cancel₀ (pow_ne_zero _ hg) he⟩

structure PrimitivePair (v p q : Poly) extends RationalPair v p q where
  coprime : IsRelPrime A B
  positive : 0 < degree

theorem RationalPair.primitive {v p q : Poly} (u : RationalPair v p q) :
    Nonempty (PrimitivePair v p q) := by
  obtain ⟨A,B,g,hcop,ha,hb⟩ := UniqueFactorizationMonoid.exists_reduced_factors' u.A u.B u.den
  have hg : g ≠ 0 := left_ne_zero_of_mul (hb ▸ u.den : g*B ≠ 0)
  have hB : B ≠ 0 := right_ne_zero_of_mul (hb ▸ u.den : g*B ≠ 0)
  have hi (c : ℝ) : A ≠ C c * B := by
    intro e
    apply u.independent c
    rw [← ha, ← hb, e]
    ring
  have hA : A ≠ 0 := by simpa using hi 0
  have hA' : u.A ≠ 0 := by simpa using u.independent 0
  have e : dilation A * B = A * dilation B := by
    apply mul_left_cancel₀ (dilation_ne hg)
    calc
      _ = dilation (g*A) * B := by rw [map_mul, mul_assoc]
      _ = C (2^u.degree : ℝ) * u.A * B := by rw [ha, dilation_hom u.degA]
      _ = A * (C (2^u.degree : ℝ) * u.B) := by rw [← ha, ← hb]; ring
      _ = A * dilation (g*B) := by rw [hb, dilation_hom u.degB]
      _ = _ := by rw [map_mul]; ring
  have h₁ := homogeneous_of_dvd_dilation hA
    (hcop.dvd_of_dvd_mul_right (by rw [e]; exact dvd_mul_right _ _))
  have h₂ := homogeneous_of_dvd_dilation hB
    (hcop.symm.dvd_of_dvd_mul_left (by rw [← e]; exact dvd_mul_left _ _))
  have hd : A.totalDegree = B.totalDegree := by
    have h := (u.degA.totalDegree hA').trans (u.degB.totalDegree u.den).symm
    rw [← ha, ← hb, totalDegree_mul_of_isDomain hg hA,
      totalDegree_mul_of_isDomain hg hB] at h
    exact Nat.add_left_cancel h
  have hp : 0 < A.totalDegree := by
    by_contra! hzero
    have ha0 := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hzero)
    have hb0 := totalDegree_eq_zero_iff_eq_C.mp (hd ▸ Nat.eq_zero_of_le_zero hzero :
      B.totalDegree = 0)
    have nz : B.coeff 0 ≠ 0 := fun e => hB (hb0.trans (by rw [e,map_zero]))
    apply hi (A.coeff 0 / B.coeff 0)
    conv_rhs => rhs; rw [hb0]
    rw [← map_mul, div_mul_cancel₀ _ nz]
    exact ha0
  refine ⟨⟨⟨A.totalDegree,A,B,h₁,hd.symm ▸ h₂,hB,hi,u.first,u.second,?_,?_⟩,hcop,hp⟩⟩
  · apply Presentation.cancel (g := g) _ hg
    rw [ha,hb]
    exact u.first_eq
  · apply Presentation.cancel (g := g) _ hg
    rw [ha,hb]
    exact u.second_eq

end Heat.Normal
