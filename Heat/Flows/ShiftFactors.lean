module

public import Heat.Flows.ShiftHeat
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Shift
open Polynomial

variable {K : Type*} [Field K] {d : Derivation ℤ K K} {P Q S : K[X]} {f g : ℕ → K}

variable {D : Fin 3 → Derivation ℤ K K}

open UniqueFactorizationMonoid

lemma fixed_product (d : Derivation ℤ K K) (L : Multiset K[X])
    (h : ∀ Q ∈ L, coeffDiff d Q = 0) : coeffDiff d L.prod = 0 := by
  induction L using Multiset.induction_on with
  | empty => simp
  | cons P L ih =>
    rw [Multiset.prod_cons,coeff_mul,h _ (Multiset.mem_cons_self _ _),
      ih (fun Q hQ => h Q (Multiset.mem_cons_of_mem hQ)),zero_mul,mul_zero,add_zero]

lemma moving_factor (hm : P.Monic) (h : ¬ stationary D P) :
    ∃ Q : K[X], Q.Monic ∧ Irreducible Q ∧ Q ∣ P ∧ ¬ stationary D Q := by
  classical
  by_contra! hh
  apply h
  intro i
  have he := leadingCoeff_mul_prod_normalizedFactors P
  rw [hm.leadingCoeff,map_one,one_mul] at he
  rw [←he]
  apply fixed_product
  intro Q hq
  obtain ⟨hi,hq',hd⟩ := (Polynomial.mem_normalizedFactors_iff hm.ne_zero).mp hq
  exact hh Q hq' hi hd i

lemma coeff_reduction (hm : P.Monic) (hn : coeffDiff d P ≠ 0) :
    (coeffDiff d P).natDegree < P.natDegree := by
  by_contra! hh
  apply leadingCoeff_ne_zero.mpr hn
  rw [leadingCoeff,coefficient]
  rcases hh.eq_or_lt with h|h
  · rw [←h,hm.coeff_natDegree,Derivation.map_one_eq_zero]
  rw [coeff_eq_zero_of_natDegree_lt h,map_zero]


/-- A varying irreducible factor has multiplicity at least two. -/
theorem repeated (hc : contact D P) (hm : Q.Monic) (hi : Irreducible Q)
    (hd : Q ∣ P) (hn : ¬ stationary D Q) : Q^2 ∣ P := by
  unfold stationary at hn
  push Not at hn
  obtain ⟨i,hv⟩ := hn
  have hp := hi.prime
  have hq : ¬ Q ∣ X := by
    intro h
    have hx := eq_of_monic_of_dvd_of_natDegree_le hm monic_X h
      (by rw [natDegree_X];exact hm.natDegree_pos_of_not_isUnit hi.not_isUnit)
    apply hv
    rw [←hx,dx]
  have he : Q ∣ coeffDiff (D i) P :=
    hp.dvd_of_dvd_pow ((hp.dvd_or_dvd (hd.trans (hc i))).resolve_left hq)
  obtain ⟨R,rfl⟩ := hd
  rw [coeff_mul] at he
  have ha := dvd_sub he (dvd_mul_right Q (coeffDiff (D i) R))
  rw [add_sub_cancel_right] at ha
  have hb : Q ∣ R := (hp.dvd_or_dvd ha).resolve_left
    (hm.not_dvd_of_natDegree_lt hv (coeff_reduction hm hv))
  rw [sq]
  exact mul_dvd_mul_left Q hb

theorem alternatives (hc : contact D P) (hm : P.Monic) (hl : P.natDegree ≤ 3)
    (hn : ¬ stationary D P) :
    ∃ c : K, (∃ i, D i c ≠ 0) ∧ ∃ n : ℕ, (n = 2 ∨ n = 3) ∧
      ∃ S : K[X], stationary D S ∧ P = (X + C c)^n * S := by
  obtain ⟨Q,hq,hi,hd,hv⟩ := moving_factor hm hn
  obtain ⟨S,he⟩ := repeated hc hq hi hd hv
  have hs : S.Monic := (hq.pow 2).of_mul_monic_left (he ▸ hm)
  rw [he,natDegree_mul (hq.pow 2).ne_zero hs.ne_zero,hq.natDegree_pow] at hl
  have hh := hq.natDegree_pos_of_not_isUnit hi.not_isUnit
  have hq1 : Q.natDegree = 1 := by omega
  have hQ := hq.eq_X_add_C hq1
  refine ⟨Q.coeff 0,?_,?_⟩
  · by_contra! h
    apply hv
    intro j
    rw [hQ,map_add,dx,dc,h j,map_zero,zero_add]
  by_cases hs' : stationary D S
  · exact ⟨2,Or.inl rfl,S,hs',by rw [←hQ,he]⟩
  obtain ⟨R,hr,hr',hd',hv'⟩ := moving_factor hs hs'
  have hrn := hr.natDegree_pos_of_not_isUnit hr'.not_isUnit
  have hsr : S = R := eq_of_monic_of_dvd_of_natDegree_le hr hs hd' (by omega)
  have hr₂ := repeated hc hr hr' (hd'.trans (show S ∣ P by rw [he]; exact dvd_mul_left _ _)) hv'
  rw [he,hsr,sq R] at hr₂
  have hus : R ∣ Q^2 := (mul_dvd_mul_iff_right hr.ne_zero).mp hr₂
  have hqr := eq_of_monic_of_dvd_of_natDegree_le hr hq
    (hr'.prime.dvd_of_dvd_pow hus) (by omega)
  refine ⟨3,Or.inr rfl,1,fun _ => Derivation.map_one_eq_zero _,?_⟩
  rw [←hQ,mul_one,he,hsr,←hqr,pow_succ Q 2]

end Shift
end Heat.Flows
