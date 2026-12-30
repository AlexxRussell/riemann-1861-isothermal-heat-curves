module

public import Heat.Normal.Fibres
public import Mathlib.Algebra.MvPolynomial.Nilpotent

@[expose] public section

/-! Two coprime projective fibres supported on one quadric force a splitting. -/

noncomputable section
namespace Heat.Normal
open MvPolynomial

variable {K : Type} [Field K]

lemma unit_degree {f : P K} (h : IsUnit f) : f.totalDegree = 0 :=
  (isUnit_iff_totalDegree_of_isReduced.mp h).2

lemma prime_degree {f : P K} (h : Prime f) : 0 < f.totalDegree := by
  by_contra! he
  have e := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero he)
  have hc : f.coeff 0 ≠ 0 := fun e' => h.ne_zero (e.trans (by rw [e',map_zero]))
  exact h.not_isUnit (e.symm ▸ (isUnit_iff_ne_zero.mpr hc).map C)

lemma prime_factor {f : P K} (hne : f ≠ 0) (hd : 0 < f.totalDegree) :
    ∃ g : P K, Prime g ∧ g ∣ f := by
  obtain ⟨g,hg,hgf⟩ := WfDvdMonoid.exists_irreducible_factor
    (fun e => hd.ne' (unit_degree e)) hne
  exact ⟨g,hg.prime,hgf⟩

lemma const_of_associated {f g : P K} (h : Associated f g) :
    ∃ c : K, c ≠ 0 ∧ f = C c * g := by
  obtain ⟨u,hu⟩ := h.symm
  have e := totalDegree_eq_zero_iff_eq_C.mp (unit_degree u.isUnit)
  refine ⟨(u : P K).coeff 0, ?_,?_⟩
  · exact fun h' => u.ne_zero (e.trans (by rw [h',map_zero]))
  · rw [← e,mul_comm,hu]

lemma const_of_dvd {f g : P K} (hf : f ≠ 0) (hg : g ≠ 0) (hd : f ∣ g)
    (he : g.totalDegree ≤ f.totalDegree) : ∃ c : K, c ≠ 0 ∧ g = C c * f := by
  obtain ⟨u,rfl⟩ := hd
  have hu := right_ne_zero_of_mul hg
  rw [totalDegree_mul_of_isDomain hf hu] at he
  have e := totalDegree_eq_zero_iff_eq_C.mp (show u.totalDegree = 0 by omega)
  refine ⟨u.coeff 0,fun h => hu (e.trans (by rw [h,map_zero])),?_⟩
  rw [← e,mul_comm]

theorem split_quadric {f g q : P K}
    (hq : q ≠ 0) (hq2 : q.totalDegree = 2)
    (hf : f ≠ 0) (hf' : 0 < f.totalDegree) (hg : g ≠ 0) (hg' : 0 < g.totalDegree)
    (hc : IsRelPrime f g) (hfd : f ∣ q^3) (hgd : g ∣ q^3) :
    ∃ l k : P K, l.totalDegree = 1 ∧ k.totalDegree = 1 ∧
      ∃ (a b c : K) (i j : ℕ), q = C a * (l*k) ∧ f = C b * l^i ∧ g = C c * k^j := by
  obtain ⟨l,hl,hlf⟩ := prime_factor hf hf'
  obtain ⟨k,hk,hkg⟩ := prime_factor hg hg'
  have hlq := hl.dvd_of_dvd_pow (hlf.trans hfd)
  have hkq := hk.dvd_of_dvd_pow (hkg.trans hgd)
  have hprod := ((hc.of_dvd_left hlf).of_dvd_right hkg).mul_dvd hlq hkq
  have hdeg := totalDegree_le_of_dvd_of_isDomain hprod hq
  have hposl := prime_degree hl
  have hposk := prime_degree hk
  rw [totalDegree_mul_of_isDomain hl.ne_zero hk.ne_zero] at hdeg
  obtain ⟨a,ha,eq⟩ := const_of_dvd (mul_ne_zero hl.ne_zero hk.ne_zero) hq hprod
    (by rw [totalDegree_mul_of_isDomain hl.ne_zero hk.ne_zero]; omega)
  have hq' : q ∣ l*k := by
    rw [eq]
    exact (IsUnit.mul_left_dvd ((isUnit_iff_ne_zero.mpr ha).map C)).mpr (dvd_refl _)
  have hq3 := pow_dvd_pow_of_dvd hq' 3
  rw [mul_pow] at hq3
  have hfl : f ∣ l^3 :=
    (hc.of_dvd_right hkg).pow_right.dvd_of_dvd_mul_right (hfd.trans hq3)
  have hgk : g ∣ k^3 :=
    (hc.symm.of_dvd_right hlf).pow_right.dvd_of_dvd_mul_left (hgd.trans hq3)
  obtain ⟨i,_,hi⟩ := (dvd_prime_pow hl 3).mp hfl
  obtain ⟨j,_,hj⟩ := (dvd_prime_pow hk 3).mp hgk
  obtain ⟨b,_,eb⟩ := const_of_associated hi
  obtain ⟨c,_,ec⟩ := const_of_associated hj
  exact ⟨l,k,by omega,by omega,a,b,c,i,j,eq,eb,ec⟩

end Heat.Normal
