module

public import Heat.Normal.PolynomialPair
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic

@[expose] public section

/-! A denominator of order at least two divides the quadric, unless it is a
cube of one line and the quadric is its square. -/

noncomputable section
namespace Heat.Normal
open MvPolynomial

lemma linear_prime {B : Poly} (hn : B ≠ 0) (hd : B.IsHomogeneous 1) : Prime B := by
  apply Irreducible.prime
  apply irreducible_of_totalDegree_eq_one (hd.totalDegree hn)
  obtain ⟨i,hi⟩ := exists_coeff_ne_zero hn
  intro x hx
  exact isUnit_iff_ne_zero.mpr (ne_zero_of_dvd_ne_zero hi (hx i))

lemma homogeneous_linear_factor {l q : Poly} {a : ℝ} (hd : l.totalDegree = 1)
    (hq : q.IsHomogeneous 2) (ha : a ≠ 0) (he : q = C a * l^2) : l.IsHomogeneous 1 := by
  have hzero : constantCoeff q = 0 := hq.coeff_eq_zero (d := 0) (by simp)
  rw [he,map_mul,map_pow,constantCoeff_C,constantCoeff_eq] at hzero
  have h0 : l.coeff 0 = 0 := by simpa [ha] using hzero
  intro d h
  have hn : d ≠ 0 := by rintro rfl; contradiction
  have hle : d.degree ≤ 1 := (le_totalDegree (mem_support_iff.mpr h)).trans_eq hd
  have hzero : d.degree ≠ 0 := mt (Finsupp.degree_eq_zero_iff d).mp hn
  have e : d.degree = 1 := by omega
  simpa only [Finsupp.degree_eq_weight_one, Pi.one_def] using e

lemma homogeneous_quotient {B f : Poly} {d n : ℕ}
    (hb : B.IsHomogeneous d) (hn : B ≠ 0)
    (h : (f*B).IsHomogeneous (n+d)) : f.IsHomogeneous n := by
  by_cases hf : f = 0
  · subst f; exact isHomogeneous_zero _ _ _
  have hd := h.totalDegree (mul_ne_zero hf hn)
  rw [totalDegree_mul_of_isDomain hf hn,hb.totalDegree hn] at hd
  have e : dilation f = C ((2:ℝ)^n) * f := by
    apply mul_right_cancel₀ (dilation_ne hn)
    rw [← map_mul,dilation_hom h,dilation_hom hb,pow_add,map_mul]
    ring
  exact (Nat.add_right_cancel hd) ▸ homogeneous_of_eigen hf e

theorem polar_denominator {B q : Poly} (hB : B ≠ 0) (hq : q.IsHomogeneous 2) (hn : q ≠ 0)
    (hd : B^2 ∣ q^3) : B ∣ q ∨ ∃ (l : Poly) (a b : ℝ), l.IsHomogeneous 1 ∧
      l ≠ 0 ∧ a ≠ 0 ∧ b ≠ 0 ∧ q = C a*l^2 ∧ B = C b*l^3 := by
  obtain ⟨l,k,g,hcop,he,hf⟩ := UniqueFactorizationMonoid.exists_reduced_factors' B q hn
  have hg : g ≠ 0 := left_ne_zero_of_mul (hf ▸ hn : g*k ≠ 0)
  have hk : k ≠ 0 := right_ne_zero_of_mul (hf ▸ hn : g*k ≠ 0)
  have hl : l ≠ 0 := right_ne_zero_of_mul (he ▸ hB : g*l ≠ 0)
  by_cases hu : IsUnit l
  · left
    rw [← he,← hf,hu.mul_right_dvd]
    exact dvd_mul_right _ _
  have hl' : 0 < l.totalDegree := by
    by_contra! hle
    have e := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hle)
    have hc : l.coeff 0 ≠ 0 := fun h => hl (e.trans (by rw [h,map_zero]))
    exact hu (e.symm ▸ (isUnit_iff_ne_zero.mpr hc).map C)
  have hd' : l^2 ∣ g := by
    apply (hcop.pow (m := 2) (n := 3)).dvd_of_dvd_mul_right
    apply (mul_dvd_mul_iff_left (pow_ne_zero 2 hg)).mp
    rw [← mul_assoc,← pow_succ,← mul_pow,← mul_pow,he,hf]
    exact hd
  have hdg := totalDegree_le_of_dvd_of_isDomain hd' hg
  rw [pow_two,totalDegree_mul_of_isDomain hl hl] at hdg
  have hdq := hq.totalDegree hn
  rw [← hf,totalDegree_mul_of_isDomain hg hk] at hdq
  obtain ⟨b,hb,eg⟩ := const_of_dvd (pow_ne_zero 2 hl) hg hd'
    (by rw [pow_two,totalDegree_mul_of_isDomain hl hl]; omega)
  obtain ⟨a,ha,eq⟩ := const_of_dvd (pow_ne_zero 2 hl) hn
    (hd'.trans (by rw [← hf]; exact dvd_mul_right _ _))
    (by rw [hq.totalDegree hn,pow_two,totalDegree_mul_of_isDomain hl hl]; omega)
  exact Or.inr ⟨l,a,b,homogeneous_linear_factor (by omega) hq ha eq,hl,ha,hb,eq,
    by rw [← he,eg,mul_assoc,← pow_succ]⟩

theorem excessive_denominator {B q : Poly} (hB : B ≠ 0) (h1 : B.IsHomogeneous 1)
    (hq : q.IsHomogeneous 2) (hn : q ≠ 0) (hd : B ∣ q)
    {m : ℕ} (h : B^(m+1) ∣ q^m) : ∃ c : ℝ, q = C c*B^2 := by
  obtain ⟨D,hD⟩ := hd
  have hB' : B ∣ D := by
    rw [hD,mul_pow,pow_succ,mul_dvd_mul_iff_left (pow_ne_zero _ hB)] at h
    exact (linear_prime hB h1).dvd_of_dvd_pow h
  have hq' : B^2 ∣ q := by
    rw [pow_two,hD]
    exact mul_dvd_mul_left _ hB'
  obtain ⟨c,_,e⟩ := const_of_dvd (pow_ne_zero 2 hB) hn hq'
    (by rw [hq.totalDegree hn,(h1.pow _).totalDegree (pow_ne_zero 2 hB)])
  exact ⟨c,e⟩

end Heat.Normal
